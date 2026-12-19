import LeapsInBounds.Proofs.A25.EdgeLong4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {K L R Z : ℤ}
lemma tollFar20 (g : Good x) (p : TariffPlan K L R Z) (e : D x i j=20) :
    28*(fares x i+fares x j)+R*(deficit x i+deficit x j)+L*(tollW x i+tollW x j) ≤
    (28*K+76+L)*(score x i+score x j)+(tollG x i+tollG x j)+Z*(deg x 22 i+deg x 22 j) := by
  have rev : D x j i=20 := by rw [Dsymm,e]
  have f : 20 ≤ D x i j := by omega
  have fr : 20 ≤ D x j i := by omega
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have u := (isoInfo g f).1 e;have v := (isoInfo g fr).1 rev
  norm_num at u v
  have lo := floorFar g i j;have r := sumFares g f
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  have := (farCharges g f).2.1 e;have := (biasedFar g e).1;have := (biasedFar g rev).1
  have a := scale20 p (deg x 18 i) (deg x 18 j) (deg x 14 i+deg x 14 j) (H x i+H x j) (fares x i+fares x j)
      (deg_nn _ _ _) (deg_nn _ _ _) (add_nonneg (deg_nn _ _ _) (deg_nn _ _ _)) (fiveTips20 g e)
      (by intro d;have := sharp20 g e d;omega) (by omega) (by intro d;have := fourAt20 g e d;omega) (by omega)
      (by intro d y;have := paidSmall20 g e d y;omega)
  rw [e] at l;unfold fare at l
  have m := a (by convert l using 2 <;> ring_nf)
  have d : deg x 22 i+deg x 22 j=0 := by
    have a := degHere x i j;rw [e] at a;have c := degHere x j i;rw [rev] at c
    have := (farIso g f).1;have := (farIso g fr).1
    have := deg_nn x 22 i;have := deg_nn x 24 i;have := deg_nn x 22 j;have := deg_nn x 24 j;omega
  obtain ⟨a1,a2,a3⟩ := tollMate g f
  rw [a1,a2,a3,d,mul_zero,add_zero,
    show score x i+score x j=14-3*(deg x 18 i+deg x 18 j)+(deg x 14 i+deg x 14 j) by omega,
    show deficit x i+deficit x j=10-(deg x 18 i+deg x 18 j) by unfold deficit;omega,
    show 48-8*gap x i j=16 by simp [gap,n,e]]
  exact m

lemma tollSolo (g : Good x) (p : TariffPlan (parityCount x) L R Z) (z : ∀ j, D x i j<20) (r : mate x i=i) :
    28*fares x i+R*deficit x i+L*tollW x i ≤
    (28*parityCount x+76+L)*score x i+tollG x i+Z*deg x 22 i := by
  have h := seatsBound g i;have l := seatsEq g i
  have v := soloScale p (deg x 14 i) (deficit x i) (seats x i) (H x i) (deg_nn _ _ _) (defPos4 g i)
    (by unfold deficit;have := deg_nn x 18 i;omega) h.1 l (by omega)
  have w : deg x 22 i=0 := by apply sum_eq_zero;intro j _;have := z j;unfold E;split <;> omega
  rw [w,mul_zero,add_zero,tollG,r,show gap x i i=0 by simp [gap],mul_zero,zero_mul,mul_zero,add_zero,
    tollW,ite_eq_left r,solo x z]
  exact le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (shadeSolo g z) (by decide : (0:ℤ) ≤ 28)) le_rfl) le_rfl) v

end A25.EvenCase
