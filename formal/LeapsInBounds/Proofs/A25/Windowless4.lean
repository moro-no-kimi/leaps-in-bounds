import LeapsInBounds.Proofs.A25.Weight4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 54}

lemma col13 (g : Good x) : 1056 ≤ B x+13*A x := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => small_pair54 x a b))
  have l := sum_le_sum (s:=univ) (fun a _ => a_small54 x a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h l
  have e := energy_eq g; norm_num at e; unfold energy at e
  unfold A; nlinarith only [h,l,e,sq_nonneg ((∑ a, ev x a)-6)]

theorem weightedSpread (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2)
    (z : ℤ) (cz : ∀ i, z ≤ deg x 16 i) :
    2*(spreadSum x-20*A x+1944)+128*z*(108-N x 16) ≤ 36*A x+156*N x 14+N x 14 ^ 2 := by
  have p (i : I) (_ : i ∈ univ) : 2*(H x i ^ 2 - 20*H x i + 36) + 128*z*(2-deg x 16 i) +
      12*(deg x 14 i*H x i) + 16*deg x 14 i ^ 2 ≤ 152*deg x 14 i := by
    rw [(regular54 g d i).2.2.2]
    have h := sub_nonneg.mpr (c i)
    nlinarith only [mul_nonneg (deg_nn x 14 i) h,mul_nonneg (sub_nonneg.mpr (cz i)) h]
  have y := sum_le_sum (s:=univ) p
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,massH] at y
  have u := degreeProjection g 6
  unfold spreadSum N; unfold N bSquare at u; nlinarith only [y,u]

lemma countScreen (a b c n v : ℤ) (cn : c%2=0) (nn : n%2=0) (n1 : 20 ≤ n) (n2 : n ≤ 32) (c2 : c ≤ 108)
    (ea : a=972-8*c-4*n) (eb : b=972-3*a-8*n) (lb : 576 ≤ b) (ub : 1056 ≤ b+13*a)
    (o : 1152+4*a ≤ 2*b+2*(v-54*a)+a^2)
    (t : 2*(v-20*a+1944)+128*0*(108-c) ≤ 36*a+156*n+n^2) :
    100 ≤ c ∧ c ≤ 106 ∧ (c=106 → n ≤ 24) ∧ (c=104 → n ≤ 26) ∧
    (c=102 → n ≤ 30) ∧ (c=100 → 30 ≤ n) := by
  have e : c ≠ 108 := by
    intro p; have hn : n=20 := by omega
    have ha : a=28 := by omega
    have hb : b=728 := by omega
    rw [ha,hb] at o; rw [ha,hn] at t; omega
  omega
lemma zeroScreen (a b n v : ℤ) (nn : n%2=0) (n1 : 20 ≤ n) (n2 : n ≤ 22)
    (ea : a=972-8*106-4*n) (eb : b=972-3*a-8*n)
    (o : 1152+4*a ≤ 2*b+2*(v-54*a)+a^2)
    (t : 2*(v-20*a+1944)+128*1*(108-106) ≤ 36*a+156*n+n^2) : False := by
  rcases (show n=20 ∨ n=22 by omega) with rfl|rfl <;> rw [ea] at eb o t <;> rw [eb] at o <;> norm_num at o t <;> omega

/-- Alternative to the full fan in the regular branch. All counts here are ordered. -/
def sparse (x : Code 54) : Prop := (∀ i, deg x 16 i ≤ 2) ∧ (∃ i, deg x 16 i ≤ 1) ∧
    (N x 14 % 2 = 0 ∧ N x 16 % 2 = 0) ∧ 20 ≤ N x 14 ∧ N x 14 ≤ 32 ∧
    100 ≤ N x 16 ∧ N x 16 ≤ 106 ∧
    (N x 16=106 → N x 14 ≤ 24 ∧ (N x 14 ≤ 22 → ∃ i, deg x 16 i = 0)) ∧
    (N x 16=104 → N x 14 ≤ 26) ∧ (N x 16=102 → N x 14 ≤ 30) ∧ (N x 16=100 → 30 ≤ N x 14)

theorem regularSplit (g : Good x) (d : N x 18 = 270) : (∃ i, fan x i) ∨ sparse x := by
  by_cases full : ∃ i, deg x 16 i = 3
  · obtain ⟨i,e⟩ := full; have a := (regular54 g d i).1
    refine .inl ⟨i,e,a,?_⟩; intro j h; have q := (regular54 g d j).1
    exact ⟨q,cleanBridge g h a q e⟩
  have c (i : I) : deg x 16 i ≤ 2 := by have := (regular54 g d i).2.1; have : deg x 16 i ≠ 3 := fun h => full ⟨i,h⟩; omega
  have cu : N x 16 ≤ 108 := by simpa [N] using (sum_le_sum (s:=univ) (fun i _ => c i))
  have nb := countEven x 14 (by decide); have nc := countEven x 16 (by decide)
  have bn : 20 ≤ N x 14 := by by_contra! h; exact full (forcedCenter18 g d (by omega))
  obtain ⟨s,ea,eb⟩ := regularTotals g d
  have bu : N x 14 ≤ 32 := by rw [← s]; exact (scoreFloor g).1
  have o := oddSpread g 1 (.inl rfl); norm_num at o
  have t := weightedSpread g d c 0 (deg_nn x 16)
  obtain ⟨l,u,y,z,v,w⟩ := countScreen _ _ _ _ _ nc nb bn bu cu ea eb (columns54 g).1 (col13 g) o t
  have small : ∃ i, deg x 16 i ≤ 1 := by
    by_contra! h
    have q := sum_le_sum (s:=univ) (fun i _ => show (2:ℤ) ≤ deg x 16 i by have := h i; omega)
    have : 108 ≤ N x 16 := by simpa [N] using q
    omega
  refine .inr ⟨c,small,⟨nb,nc⟩,bn,bu,l,u,?_,z,v,w⟩
  intro eq; refine ⟨y eq,?_⟩; intro h; by_contra! non
  have t1 := weightedSpread g d c 1 (fun i => by have := non i; have := deg_nn x 16 i; omega)
  rw [eq] at ea t1
  exact zeroScreen _ _ _ _ nb bn h ea eb o t1

theorem refinedCases (bad : ¬ UpperBound 25 12 53) : ∃ y : Code 54, Good y ∧
    21 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
    ((164 ≤ N y 18 ∧ N y 18 ≤ 268 ∧ N y 18 % 2 = 0) ∨
     (N y 18 = 270 ∧ ((∃ i, fan y i) ∨ sparse y))) := by
  obtain ⟨y,g,l,m⟩ := cases53 bad
  refine ⟨y,g,l,?_⟩
  rcases m with n|⟨e,_⟩
  · exact .inl n
  exact .inr ⟨e,regularSplit g e⟩
end A25.EvenCase
