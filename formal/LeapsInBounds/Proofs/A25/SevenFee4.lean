import LeapsInBounds.Proofs.A25.PeakLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma sevenRow (g : Good x) (k : parityCount x=7) (i : I) :
    fares x i+fares x (mate x i)+22*deg x 22 i ≤
    14*(deg x 14 i+deg x 14 (mate x i))+20*slackV x i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have u := fareSolo g z;have l := slackSolo z r;have h := (seatsBound g i).1
    have p := add_nonneg (mul_nonneg (show (0:ℤ) ≤ 2 by decide) (deg_nn x 14 i))
      (mul_nonneg (show (0:ℤ) ≤ 2 by decide) (defPos4 g i))
    have t := mul_le_mul_of_nonneg_right h p;rw [k] at t;rw [r];omega
  generalize hj : mate x i=j at *
  have r := sumFares g e
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  have := deg_nn x 14 i;have := deg_nn x 14 j;have := deg_nn x 18 i;have := deg_nn x 18 j
  rcases farKind g e with v|v
  · have := slack20 g v;have := fiveTips20 g v;have := (biasedFar g v).1
    have := (biasedFar g (show D x j i=20 by rw [Dsymm,v])).1
    rw [v] at l;unfold fare at l;split_ifs at l <;> omega
  have := slack22 g v;have := fiveMarks g v
  have := ((isoInfo g e).2.1 v).2;have := ((isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e)).2.1 (by rw [Dsymm,v])).2
  rw [v] at l;unfold fare at l;split_ifs at l;omega
lemma sevenFee (g : Good x) (k : parityCount x=7) : 224+11*N x 22 ≤ 14*N x 14+10*Slack x := by
  have h := sum_le_sum (s:=univ) fun i _ => sevenRow g k i
  rw [sum_add_distrib,pairSum g,← mul_sum,sum_add_distrib,← mul_sum,pairSum g,← mul_sum] at h
  have t := sum_le_sum (s:=univ) fun a _ => tariffSite g a
  rw [← mul_sum,sum_comm] at t;change 32*parityCount x ≤ ∑ i, fares x i at t
  change 2*(∑ i : I, fares x i)+22*N x 22 ≤ 14*(2*N x 14)+20*Slack x at h;omega

end A25.EvenCase