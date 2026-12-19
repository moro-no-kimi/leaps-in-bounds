import LeapsInBounds.Proofs.A25.FlowSolo4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma longFare12 (g : Good x) (m : D x i j=22) :
    fares x i+fares x j+24 ≤ 12*(deg x 14 i+deg x 14 j) := by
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
lemma zeroFare (g : Good x) (q : Slack x=0) (i : I) :
    fares x i+fares x (mate x i)+24*deg x 22 i ≤ 12*(deg x 14 i+deg x 14 (mate x i)) := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have v := fareSolo g z;rw [zeroSolo g q r z] at v
    have := mul_le_mul_of_nonneg_right (flowSolo g q z) (deg_nn x 14 i)
    rw [r,(slackSolo z r).2.2];nlinarith only [this,v]
  have f := zeroKind g q e;rw [(slack22 g f).2.2,mul_one];exact longFare12 g f

theorem slackPositive (g : Good x) : 2 ≤ Slack x := by
  have p := slackTotal g;have l := (flatTotals g).1;have y := countEven x 20 (by decide)
  by_contra! h;have q : Slack x=0 := by omega
  clear p l y h
  have w := sum_le_sum (s:=univ) fun i _ => zeroFare g q i
  rw [sum_add_distrib,pairSum g,← mul_sum,← mul_sum,pairSum g] at w
  have t := sum_le_sum (s:=univ) fun a _ => tariffSite g a
  rw [← mul_sum,sum_comm] at t;change 32*parityCount x ≤ ∑ i, fares x i at t
  change 2*(∑ i : I, fares x i)+24*N x 22 ≤ 12*(2*N x 14) at w
  have a := zeroSeven g q;have b := budget32 g;rw [a] at b;norm_num at b;have := zeroShape g q;omega

end A25.EvenCase
