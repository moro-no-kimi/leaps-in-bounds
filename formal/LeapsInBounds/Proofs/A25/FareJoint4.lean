import LeapsInBounds.Proofs.A25.FarePair4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma fareJoint (g : Good x) (e : 20 ≤ D x i j) :
    fareChecks (fares x i+fares x j) (waste x i+waste x j) (deficit x i+deficit x j) := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have h := isoInfo g e;have t := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e);rw [Dsymm x j i] at t
  have := lengths g i j n;have := noLast g i j;have := deg_nn x 14 i;have := deg_nn x 14 j
  have r := sumFares g e
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · have y := h.1 m;have z := t.1 m
    have := (farCharges g e).2.1 m;have := (biasedFar g m).1
    have := (biasedFar g (show D x j i=20 by rw [Dsymm,m])).1
    have v := fare20 (deg x 18 i) (deg x 18 j) (deg x 14 i+deg x 14 j) (fares x i+fares x j)
      (deg_nn _ _ _) (deg_nn _ _ _) (by omega) (fiveTips20 g m) (by omega) (by omega)
    rw [m] at l;unfold fare at l
    have f := v (by convert l using 2 <;> ring_nf)
    unfold fareChecks at f ⊢;unfold waste deficit;omega
  have u := h.2.1 m;have v := t.2.1 m
  have b := fare22 (deg x 14 i+deg x 14 j) (fares x i+fares x j) (fiveMarks g m)
  have f : fare x i j+fare x j i=max 8 (deg x 14 i+deg x 14 j-6)+max 8 (deg x 14 i+deg x 14 j-6) := by
    simp [fare,u.2,v.2,add_comm (deg x 14 i)]
  rw [m,f,show (25:ℤ)-22=3 by decide] at l
  have q := b l (by
    intro d
    have := iso22H g m;have := iso22H g (show D x j i=22 by rw [Dsymm];exact m)
    have := activeMod x i j;have := activeSameBound x i j
    rw [f,d] at r;norm_num at r;omega)
  unfold fareChecks at q ⊢;unfold waste deficit;omega

end A25.EvenCase