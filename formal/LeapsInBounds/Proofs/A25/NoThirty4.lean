import LeapsInBounds.Proofs.A25.Load4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma signedLower (x : Code 54) (i : I) : -2*H x i ≤ A x := by
  have z (a : J) : -2*(X x i a*s x a) ≤ s x a ^ 2 := by
    have h : s x a ≤ -2 ∨ s x a = 0 ∨ 2 ≤ s x a := by rw [s_eq]; omega
    rcases Xpm x i a with y|y <;> rw [y] <;> rcases h with p|p|p <;> nlinarith only [p]
  simpa only [H,A,← mul_sum] using (sum_le_sum (s:=univ) (fun a _ => z a))
lemma wedgeArithmetic (b c w l : ℤ) (bc : 0 ≤ b) (cl : 0 ≤ c) (cu : c ≤ 2) (h : b+2*c ≤ 12)
    (linkB : l ≤ c) (zero : b=0 → l=0) (small : w ≤ 3*b*(b-1))
    (p : 4*w+25*((0+b)%2) ≤ b^2+24*b-6*0*b+25*0^2)
    (q : 4*w+25*((1+b)%2) ≤ b^2+24*b-6*1*b+25*1^2) :
    12*l+3*w ≤ 24*b := by
  rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem weightedTriangles (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2) (a : A x ≤ 60) :
    cyc (gap x) (gap x) (gap x) ≤ 24*N x 14 := by
  apply (incidenceUpper g d).trans; unfold N; rw [mul_sum]; apply sum_le_sum; intro i _
  have y := signedLower x i; rw [(regular54 g d i).2.2.2] at y
  obtain ⟨l,z⟩ := linkCap x c i
  exact wedgeArithmetic _ _ _ _ (deg_nn x 14 i) (deg_nn x 16 i) (c i) (by omega) l z (gapSmall g d i) (gapSOS g i 0) (gapSOS g i 1)

/-- The former (30,100) obstruction cannot occur, irrespective of its degree lists or graph. -/
theorem noThirty (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2)
    (b : N x 14 = 30) (n : N x 16 = 100) : False := by
  have a := (regularTotals g d).2.1
  have h := weightedTriangles g d c (by omega)
  have := triangleDemand g d b n; omega

end A25.EvenCase
