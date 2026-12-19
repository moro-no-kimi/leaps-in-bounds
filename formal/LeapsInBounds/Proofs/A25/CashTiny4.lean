import LeapsInBounds.Proofs.A25.CashSolo4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma paidTiny (g : Good x) (e : D x i j=20) (h : 1 ≤ deg x 18 i+deg x 18 j ∧ deg x 18 i+deg x 18 j ≤ 3)
    (y : deg x 14 i+deg x 14 j ≤ 3) : fares x i+fares x j ≤ 20+H x i+H x j ∧
    (deg x 18 i+deg x 18 j=3 → deg x 14 i+deg x 14 j=0 →
      fares x i+fares x j ≤ 16+H x i+H x j ∧ H x i+H x j ≤ 16) := by
  have rev : D x j i=20 := by rw [Dsymm,e]
  have p : deg x 18 i+deg x 18 j=3 → deg x 14 i+deg x 14 j=0 → activeSame x i j ≤ 4 ∧ H x i+H x j ≤ 16 ∧ -16 ≤ H x i+H x j := by
    have f := ((isoInfo g e.ge).1 e).2;have u := ((isoInfo g rev.ge).1 rev).2
    norm_num at f u
    have := activeSameBound x i j;have := activeMod x i j;have := floorFar g i j;have := flatSum g i j;omega
  have t := fareTilt g e.ge _ rfl;have z := fareTilt g (i:=j) (j:=i) (by rw [Dsymm,e]) _ rfl
  have sy : activeSame x j i=activeSame x i j := by unfold activeSame;simp [same,eq_comm]
  rw [sy] at z
  have := deg_nn x 18 i;have := deg_nn x 18 j;have := activeSameBound x i j;have := floorFar g i j
  have n : deg x 18 i≠0 → fare x i j=0 := by intro q;unfold fare;rw [ite_eq_right q];omega
  have m : deg x 18 j≠0 → fare x j i=0 := by intro q;unfold fare;rw [ite_eq_right q];omega
  by_cases a : deg x 18 i=0
  · rw [m (by omega)] at z;rw [show fare x i j=8 by unfold fare;rw [ite_eq_left a];omega] at t;omega
  rw [n a] at t
  by_cases b : deg x 18 j=0
  · rw [show fare x j i=8 by unfold fare;rw [ite_eq_left b];omega] at z;omega
  rw [m b] at z;omega
lemma longFare14 (g : Good x) (m : D x i j=22) :
    fares x i+fares x j+36 ≤ 14*(deg x 14 i+deg x 14 j) := by
  have e : 20 ≤ D x i j := by omega
  have u := (isoInfo g e).2.1 m
  have v := (isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e)).2.1 (by rw [Dsymm,m])
  have r := sumFares g e
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  have f : fare x i j+fare x j i=max 8 (deg x 14 i+deg x 14 j-6)+max 8 (deg x 14 i+deg x 14 j-6) := by
    simp [fare,u.2,v.2,add_comm (deg x 14 i)]
  rw [m,f,show (25:ℤ)-22=3 by decide] at l
  by_cases d : deg x 14 i+deg x 14 j=5
  · have := iso22H g m;have := iso22H g (show D x j i=22 by rw [Dsymm];exact m)
    have := activeMod x i j;have := activeSameBound x i j
    rw [f,d] at r;norm_num at r;omega
  have := fiveMarks g m;omega

end A25.EvenCase