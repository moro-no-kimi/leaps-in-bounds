import LeapsInBounds.Proofs.A25.Modular4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 54}

lemma columnTrade (g : Good x) : 1200 ≤ B x + 25*A x := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => small_pair54 x a b))
  have l := sum_le_sum (s:=univ) (fun a _ => a_small54 x a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h l
  have e := energy_eq g; norm_num at e; unfold energy at e
  unfold A; nlinarith only [h,l,e,sq_nonneg (∑ a, ev x a)]
lemma spreadArith (a b s v : ℤ) (lo : 1200 ≤ b+25*a) (hi : 576 ≤ b)
    (eq : 8*s+3*a+b=972) (nn : 0 ≤ s)
    (l : 1152+4*a ≤ 2*1^2*b + 2*1*(v-54*a) + a^2)
    (m : 1914+4*a ≤ 10*b + 4*(v-54*a) + a^2)
    (u : 1152+4*a ≤ 2*3^2*b + 2*3*(v-54*a) + a^2) :
    1729+8*s ≤ v - 20*a + 1944 := by
  rcases (show (10 ≤ a ∧ a ≤ 72) ∨ (72 ≤ a ∧ a ≤ 88) ∨ (88 ≤ a ∧ a ≤ 132) by omega) with c|c|c
  · nlinarith only [l,eq,c.1,c.2,mul_nonneg (show 0 ≤ a-10 by omega) (show 0 ≤ 72-a by omega)]
  · nlinarith only [m,eq,nn,c.1,c.2,mul_nonneg (show 0 ≤ a-72 by omega) (show 0 ≤ 88-a by omega)]
  · nlinarith only [u,eq,nn,c.1,c.2,mul_nonneg (show 0 ≤ a-88 by omega) (show 0 ≤ 132-a by omega)]
lemma massH (x : Code 54) : ∑ i, H x i = A x := by
  unfold H A; rw [sum_comm]; simp only [← sum_mul,sq,s]
/-- A global variance cost, without any regularity assumption. -/
theorem varianceCost (g : Good x) (nn : 0 ≤ S x) :
    1729+8*S x ≤ ∑ i, (H x i - 2)*(H x i - 18) := by
  have e := scoreEq g; norm_num at e
  have h := spreadArith (A x) (B x) (S x) (spreadSum x) (columnTrade g) (columns54 g).1 e nn
    (oddSpread g 1 (.inl rfl)) (evenSpread g) (oddSpread g 3 (.inr rfl))
  have q (z : ℤ) : (z-2)*(z-18) = z^2-20*z+36 := by ring
  simp only [q,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold spreadSum at h; omega

def fullCount (x : Code 54) (n : ℤ) : ℤ := ∑ i, if deg x 16 i = n then 1 else 0
lemma regularInfo (g : Good x) (d : N x 18 = 270) (b : N x 14 = 0) (i : I) :
    deg x 18 i = 5 ∧ deg x 14 i = 0 ∧ deg x 16 i ≤ 3 ∧ score x i = 0 ∧ H x i = 18 - 8*deg x 16 i := by
  have a (v : I) : deg x 18 v = 5 := by
    have z := single_le_sum (s:=univ) (f:=fun j => 5-deg x 18 j) (fun j _ => sub_nonneg.mpr (cap18 g j)) (mem_univ v)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at z
    have := cap18 g v; unfold N at d; omega
  have l : deg x 14 i = 0 := by
    have := single_le_sum (s:=univ) (f:=fun j => deg x 14 j) (fun j _ => deg_nn x 14 j) (mem_univ i)
    have := deg_nn x 14 i; unfold N at b; omega
  have far (j : I) : D x i j < 20 := by
    by_contra! e
    by_cases p : D x i j = 20
    · have := edge20 g p; have := a i; have := a j; omega
    have n : i ≠ j := by rintro rfl; rw [Dself] at e; omega
    have := g i j n; have := (farIso g e).2.1 (by omega); have := a i; omega
  have z : score x i = 0 := by rw [solo x far,deficit,a,l]; decide
  refine ⟨a i,l,cap16 g (a i),z,?_⟩
  unfold score at z; rw [rowH g]; have := deg_nn x 20 i; have := deg_nn x 22 i; have := deg_nn x 24 i; have := a i; omega
lemma regularSpread (g : Good x) (d : N x 18 = 270) (b : N x 14 = 0) :
    (∑ i, (H x i-2)*(H x i-18)) = 192*fullCount x 3 - 64*fullCount x 1 := by
  unfold fullCount; rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  obtain ⟨_,_,u,_,h⟩ := regularInfo g d b i
  have := deg_nn x 16 i
  rw [h]; rcases (show deg x 16 i = 0 ∨ deg x 16 i = 1 ∨ deg x 16 i = 2 ∨ deg x 16 i = 3 by omega) with z|z|z|z <;> rw [z] <;> decide

theorem tenFull (g : Good x) (d : N x 18 = 270) (b : N x 14 = 0) :
    28 + fullCount x 1 ≤ 3*fullCount x 3 ∧ 10 ≤ fullCount x 3 ∧ (A x = 44 → 12 ≤ fullCount x 3) := by
  have s : S x = 0 := sum_eq_zero (fun i _ => (regularInfo g d b i).2.2.2.1)
  have z := varianceCost g s.ge
  have t := regularSpread g d b
  have nn : 0 ≤ fullCount x 1 := by apply sum_nonneg; intro i _; split <;> decide
  refine ⟨by omega,by omega,?_⟩
  intro a
  have l := oddSpread g 1 (.inl rfl); have e := scoreEq g; norm_num at e l
  have q (y : ℤ) : (y-2)*(y-18) = y^2-20*y+36 := by ring
  simp only [q,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  rw [a] at l; unfold spreadSum at l; omega

/-- In the maximally saturated, no-14 branch at least ten centers have five clean extensions. -/
theorem forcedFans (g : Good x) (d : N x 18 = 270) (b : N x 14 = 0) :
    10 ≤ fullCount x 3 ∧ ∀ i : I, deg x 16 i = 3 → deg x 18 i = 5 ∧
      ∀ j, D x i j = 18 → deg x 18 j = 5 ∧
      ∀ v ∈ arms x j i, ∀ u, (u ∈ arms x i j ∨ D x i u = 16) → D x u v = 12 := by
  refine ⟨(tenFull g d b).2.1,?_⟩
  intro i c; have p := (regularInfo g d b i).1
  refine ⟨p,?_⟩; intro j e; have q := (regularInfo g d b j).1
  exact ⟨q,cleanBridge g e p q c⟩
end A25.EvenCase
