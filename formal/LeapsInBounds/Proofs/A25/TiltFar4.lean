import LeapsInBounds.Proofs.A25.TiltFare4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma tight20arith (d e b c : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : d+e ≤ 5)
    (l : d+e=5 → 5 ≤ b) (r : 4 ≤ d+e → 0 < d ∧ 0 < e)
    (h : c ≤ 5*(max (if d=0 then 8 else 0) (d+e+b-6)+max (if e=0 then 8 else 0) (d+e+b-6)))
    (y : 15*c=80*(3*(14-3*(d+e)+b)-(10-d-e))+8*(10-d-e)) :
    d+e=5 ∧ b=5 := by split_ifs at h <;> omega
lemma tightFar (g : Good x) (h0 : N x 18=230) (e : 20 ≤ D x i j) :
    (gap x i j=4 ∧ deficit x i+deficit x j=5 ∧ score x i+score x j=4 ∧ 20 ≤ H x i+H x j) ∨
    (gap x i j=5 ∧ deficit x i+deficit x j=10 ∧
      ((score x i+score x j=5 ∧ 8 ≤ H x i+H x j) ∨ (score x i+score x j=6 ∧ 12 ≤ H x i+H x j))) := by
  have cost := tightCost g h0 i;unfold jointWaste waste deficit at cost;rw [matchEq g e] at cost
  have rev : 20 ≤ D x j i := by rw [Dsymm];exact e
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have h := isoInfo g e;have t := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e);rw [Dsymm x j i] at t
  have := lengths g i j n;have := noLast g i j;have := deg_nn x 14 i;have := deg_nn x 14 j
  have r := sumFares g e
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · left;have y := h.1 m;have z := t.1 m
    have := (farCharges g e).2.1 m;have := (biasedFar g m).1
    have := (biasedFar g (show D x j i=20 by rw [Dsymm,m])).1
    have v := tight20arith (deg x 18 i) (deg x 18 j) (deg x 14 i+deg x 14 j) (fares x i+fares x j)
      (deg_nn _ _ _) (deg_nn _ _ _) (by omega) (fiveTips20 g m) (by omega) (by omega)
    rw [m] at l;unfold fare at l
    have f := v (by convert l using 2 <;> ring_nf) (by omega)
    have := sharp20 g m f.1;norm_num at y z;rw [gap,ite_eq_right n];unfold deficit;omega
  right;have u := h.2.1 m;have v := t.2.1 m
  have b := fiveMarks g m
  have f : fare x i j+fare x j i=max 8 (deg x 14 i+deg x 14 j-6)+max 8 (deg x 14 i+deg x 14 j-6) := by
    simp [fare,u.2,v.2,add_comm (deg x 14 i)]
  rw [m,f,show (25:ℤ)-22=3 by decide] at l
  have fi : fare x i j=8 := by unfold fare;omega
  have fj : fare x j i=8 := by unfold fare;omega
  have c := fareTilt g e 8 fi;have p := fareTilt g rev 8 fj
  have sy : activeSame x j i=activeSame x i j := by unfold activeSame;simp [same,eq_comm]
  have := iso22H g m;have := iso22H g (show D x j i=22 by rw [Dsymm,m]);rw [sy] at p;have := activeSameBound x i j;have := activeMod x i j
  rw [gap,ite_eq_right n];unfold deficit;omega

end A25.EvenCase