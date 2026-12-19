import LeapsInBounds.Proofs.A25.ShellSOS4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma charge21 (b c w l : ℤ) (bc : 0 ≤ b) (cl : 0 ≤ c) (cu : c ≤ 2) (h : b+2*c ≤ 10)
    (linkB : l ≤ c) (zero : b=0 → l=0) (small : w ≤ 3*b*(b-1))
    (p : 4*w+25*((0+b)%2) ≤ b^2+24*b-6*0*b+25*0^2)
    (q : 4*w+25*((1+b)%2) ≤ b^2+24*b-6*1*b+25*1^2)
    (a : 4*w+16*l+25*((3+1+c+b)%2) ≤ 25*3^2+145+c^2+34*c+b^2+34*b-110*3-14*3*c-6*3*b+2*c*b)
    (z : 4*w+16*l+25*((4+1+c+b)%2) ≤ 25*4^2+145+c^2+34*c+b^2+34*b-110*4-14*4*c-6*4*b+2*c*b) :
    12*l+3*w ≤ 21*b ∧ 12*l+3*w ≤ 15*b+3*b^2 := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;>
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem triangle21 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) (a : A x+4*parityCount x ≤ 96) :
    cyc (gap x) (gap x) (gap x) ≤ 21*N x 14 := by
  apply (incidenceUpper g d).trans; unfold N; rw [mul_sum]; apply sum_le_sum; intro i _
  have y := classLower x i; rw [(regular54 g d i).2.2.2] at y
  obtain ⟨l,z⟩ := linkCap x c i
  have h := (regular54 g d i).1
  exact (charge21 _ _ _ _ (deg_nn x 14 i) (deg_nn x 16 i) (c i) (by omega) l z (gapSmall g d i)
    (gapSOS g i 0) (gapSOS g i 1) (shellSOS g h 3) (shellSOS g h 4)).1

theorem exclude28 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) (n : N x 14=28) (m : N x 16=102) : False := by
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  have a : A x = 44 := by omega
  have b : B x = 616 := by omega
  obtain ⟨l,r,t⟩ := parityGrid g
  unfold missing at t
  have k : parityCount x=11 := by
    have : 9 ≤ parityCount x := by nlinarith only [b,t,sq_nonneg (parityCount x-8)]
    omega
  have w := triangle21 g d c (by omega)
  have v := highSpread g (by omega)
  have h : missing x=32 := by unfold missing; rw [b,k]; decide
  have u := nearTrace g (by omega) 14 (by omega) (by omega)
  rw [k,h] at u; rw [a] at v; have := cubicIdentity g; omega

end A25.EvenCase
