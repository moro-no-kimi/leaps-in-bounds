import LeapsInBounds.Proofs.A25.Near4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma modCell (x : Code 54) (a : J) : ∃ z : ℤ, s x a^2 = 4*ev x a+16*z := by
  have p := s_eq x a; unfold ev; norm_num at p
  rcases Int.emod_two_eq_zero_or_one (ones x a) with y|y
  · let t := (s x a-2)/4
    have u : s x a = 4*t+2 := by unfold t; omega
    exact ⟨t*t+t,by rw [y,u]; ring⟩
  let t := s x a/4
  have u : s x a = 4*t := by unfold t; omega
  exact ⟨t*t,by rw [y,u]; ring⟩
lemma parityGrid (g : Good x) : 4*parityCount x ≤ A x ∧ (A x-4*parityCount x)%16=0 ∧
    0 ≤ missing x := by
  choose f h using modCell x
  have y := sum_congr (s₁:=univ) rfl (fun a _ => h a)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at y
  have z := sum_le_sum (s:=univ) (fun a _ => a_small54 x a); rw [← mul_sum] at z
  have l := (lossSize x 0 0).1.trans (lossOne g 0 0)
  unfold A parityCount; exact ⟨z,by omega,l⟩
lemma classLower (x : Code 54) (i : I) : -4*H x i ≤ A x+4*parityCount x := by
  have z (a : J) : -4*(X x i a*s x a) ≤ s x a ^ 2+4*ev x a := by
    rcases classVal x a with u|u
    · have l : s x a ≤ -4 ∨ s x a=0 ∨ 4 ≤ s x a := by unfold ev at u; rw [s_eq]; omega
      rw [u]; rcases Xpm x i a with y|y <;> rw [y] <;> rcases l with p|p|p <;> nlinarith only [p]
    rw [u]; nlinarith only [sq_nonneg (s x a+2*X x i a),Xsq x i a]
  simpa only [H,A,parityCount,← mul_sum,sum_add_distrib] using (sum_le_sum (s:=univ) (fun a _ => z a))
lemma classTriangles (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2) (a : A x+4*parityCount x ≤ 120) :
    cyc (gap x) (gap x) (gap x) ≤ 24*N x 14 := by
  apply (incidenceUpper g d).trans; unfold N; rw [mul_sum]; apply sum_le_sum; intro i _
  have y := classLower x i; rw [(regular54 g d i).2.2.2] at y
  obtain ⟨l,z⟩ := linkCap x c i
  exact wedgeArithmetic _ _ _ _ (deg_nn x 14 i) (deg_nn x 16 i) (c i) (by omega) l z (gapSmall g d i) (gapSOS g i 0) (gapSOS g i 1)

end A25.EvenCase
