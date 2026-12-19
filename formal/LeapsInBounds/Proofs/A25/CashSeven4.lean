import LeapsInBounds.Proofs.A25.CashTiny4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma cash7Row (g : Good x) (k : parityCount x=7) {T C : ℤ} (p : T=32 ∧ C=30 ∨ T=19 ∧ C=6) (i : I) :
    cashes x i+cashes x (mate x i)+C*deg x 20 i+36*deg x 22 i ≤
    14*(deg x 14 i+deg x 14 (mate x i))+T*slackV x i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have u := cashBonus g z;have l := slackSolo z r;have h := (seatsBound g i).1
    have t := mul_le_mul_of_nonneg_right h (mul_nonneg (show (0:ℤ) ≤ 2 by decide) (deg_nn x 14 i))
    rw [k] at t u;rw [r];have := defPos4 g i;unfold prize at u
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs at u <;> omega
  generalize hj : mate x i=j at *
  rw [cashTwin g e,cashTwin g (show 20 ≤ D x j i by rw [Dsymm];exact e)]
  rcases farKind g e with v|v
  swap
  · obtain ⟨a,b,c⟩ := slack22 g v;rw [a,b,c,mul_zero,mul_zero];have := longFare14 g v;omega
  have r := sumFares g e
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  have := deg_nn x 14 i;have := deg_nn x 14 j;have := deg_nn x 18 i;have := deg_nn x 18 j
  have := slack20 g v;have := fiveTips20 g v;have := (biasedFar g v).1
  have := (biasedFar g (show D x j i=20 by rw [Dsymm,v])).1
  have a := fivePrice g v
  have b : deg x 18 i+deg x 18 j=3 → deg x 14 i+deg x 14 j=0 → fares x i+fares x j ≤ 32 := by
    intro d y;have := (paidTiny g v (by omega) (by omega)).2 d y;omega
  rw [v] at l;unfold fare at l;rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs at l <;> omega
lemma cash7 (g : Good x) (k : parityCount x=7) {T C : ℤ} (p : T=32 ∧ C=30 ∨ T=19 ∧ C=6) :
    448+C*N x 20+36*N x 22 ≤ 28*N x 14+T*Slack x := by
  have h := sum_le_sum (s:=univ) fun i _ => cash7Row g k p i
  rw [sum_add_distrib,sum_add_distrib,pairSum g,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,pairSum g,← mul_sum] at h
  have t := cashTotal g
  change 2*(∑ i : I, cashes x i)+C*N x 20+36*N x 22 ≤ 14*(2*N x 14)+T*Slack x at h;omega

end A25.EvenCase
