import LeapsInBounds.Proofs.A25.Rebate4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma pairedStarNorm (g : Good x) (e : D x i j=20) :
    ∑ a, (3*U x i j a+vec x (both x i j 18) a)^2 ≤
      180+((both x i j 18).card:ℤ)^2-36*((both x i j 18).card:ℤ) := by
  let T := both x i j 18
  have y := Uvec g e.ge (r:=18) (by decide) (Subset.refl T)
  have p (a : J) : (3*U x i j a+vec x T a)^2=9*U x i j a^2+6*(U x i j a*vec x T a)+vec x T a^2 := by ring
  change (∑ a, (3*U x i j a+vec x T a)^2) ≤ 180+(T.card:ℤ)^2-36*(T.card:ℤ)
  simp only [p,sum_add_distrib,← mul_sum,U2,e];linarith only [y,vecBound g T]
lemma signBudget (x : Code 54) (w : J → ℤ) (h : ∀ a, w a^2 ≤ 1) :
    4*(∑ a, w a*s x a) ≤ A x+4*parityCount x := by
  have z (a : J) : 4*(w a*s x a) ≤ s x a^2+4*ev x a := by
    have := h a
    rcases classVal x a with t|t
    · have l : s x a ≤ -4 ∨ s x a=0 ∨ 4 ≤ s x a := by unfold ev at t;rw [s_eq];omega
      have u : -1 ≤ w a ∧ w a ≤ 1 := by constructor <;> nlinarith
      rw [t];rcases l with v|v|v <;> nlinarith
    rw [t]; nlinarith only [sq_nonneg (s x a-2*w a),this]
  simpa only [A,parityCount,← mul_sum,sum_add_distrib] using sum_le_sum (s:=univ) (fun a _ => z a)
lemma pairedStarBound (g : Good x) (e : D x i j=20) (d : 5 ≤ deg x 18 i+deg x 18 j) :
    3*(H x i+H x j)+(∑ v ∈ both x i j 18, H x v) ≤ if deg x 18 i+deg x 18 j=5 then 46 else 0 := by
  let T := both x i j 18
  let W (a : J) := 3*U x i j a+vec x T a
  have id : 3*(H x i+H x j)+(∑ v ∈ T, H x v)=∑ a, W a*s x a := by
    have y : ∑ v ∈ T, H x v=∑ a, vec x T a*s x a := by unfold H vec; rw [sum_comm];simp only [sum_mul]
    rw [y];simp only [W,U,H,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have h : (T.card:ℤ)=deg x 18 i+deg x 18 j := cardBoth x i j e.ge 18 (by decide)
  have t := pairedStarNorm g e
  change (∑ a, W a^2) ≤ 180+(T.card:ℤ)^2-36*(T.card:ℤ) at t
  rw [id];split
  · rename_i u;rw [h,u] at t
    have l (a : J) (_ : a ∈ univ) : 1 ≤ W a^2 := by
      apply sq_ge_one_of_odd;have p := vecParity x T a;unfold W U;have := Xpm x i a;have := Xpm x j a;omega
    have z (a : J) : W a^2 ≤ 1 := by
      have q := single_le_sum (s:=univ) (f:=fun b => W b^2-1) (fun b hb => sub_nonneg.mpr (l b hb)) (mem_univ a)
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q;omega
    have := signBudget x W z;have := normCap54 g;omega
  rename_i p;have q : (T.card:ℤ)=6 := by have := (edge20 g e).1;omega
  rw [q] at t;norm_num at t
  have z (a : J) : W a=0 := by
    have v := single_le_sum (s:=univ) (f:=fun b => W b^2) (fun b _ => sq_nonneg _) (mem_univ a)
    nlinarith only [v,t]
  simp [z]

theorem limitTwenty (g : Good x) (e : D x i j=20) (d : 5 ≤ deg x 18 i+deg x 18 j) : H x i+H x j ≤ 36 := by
  have s := supportPay g e.ge
  have p := isoInfo g e.ge;have q := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e.ge)
  rw [Dsymm x j i] at q; have := p.1 e;have := q.1 e
  by_contra! bad
  have h : 40 ≤ H x i+H x j := by omega
  have y := shellRebate g e h (by omega); rw [cardBoth x i j e.ge 18 (by decide)] at y
  have := pairedStarBound g e d; have := (edge20 g e).1;omega

theorem noDebt (g : Good x) (v : I) : 0 ≤ score x v + score x (mate x v) := by
  by_contra! bad; obtain ⟨e,h⟩ := sharpPay g v bad
  generalize hx : mate x v=w at *
  have n : v≠w := by rintro rfl;rw [Dself] at e;omega
  have a := isoInfo g e; have b := isoInfo g (i:=w) (j:=v) (by rw [Dsymm];exact e)
  rw [Dsymm x w v] at b
  have := deg_nn x 14 v;have := deg_nn x 14 w
  rcases (show D x v w=20 ∨ D x v w=22 ∨ D x v w=24 by have := lengths g v w n;omega) with y|y|y
  · have := a.1 y; have := b.1 y;have := limitTwenty g y;omega
  · have := a.2.1 y;have := b.2.1 y;omega
  have t := pairProjection x v w 6; rw [y] at t; have := (debtLower g).2.1;omega

end A25.EvenCase
