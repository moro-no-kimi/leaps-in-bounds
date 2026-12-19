import LeapsInBounds.Proofs.A25.SplitPeak4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma masks250 (g : Good x) (n : N x 18=250) :
    (Slack x=10 ∧ ((N x 20=2 ∧ N x 22=2) ∨ (N x 20=6 ∧ N x 22=0))) ∨
    (Slack x=0 ∧ ((N x 20=0 ∧ N x 22=4) ∨ (N x 20=4 ∧ N x 22=2))) := by
  have := twoFarPairs g;have := (flatTotals g).1;have := extraFar g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackTotal g;have := circCap g;have := circFit g;omega
lemma zeroGone (g : Good x) (n : N x 18=250) (s : Slack x=0) : False := by
  have := masks250 g n;have k := active713 g;have y := scoreNoLast g;have b := (scoreFloor g).1
  have r := (slackCap g).1
  obtain ⟨a,u,h,l,m,_,z⟩ := shieldPick g (by omega) ∅ (by simp;omega)
  obtain ⟨i,j,e⟩ := hasD x 22 (by omega)
  have c := cornerCross g (show 20 ≤ D x i j by omega) (fiveMarks g e) h m l (z i j e)
  have f := (scoreFloor g).2 (by omega);have := flatGrid g
  have := splitLoad g s (by omega) (by omega) (by omega);omega
lemma shape250 (g : Good x) (n : N x 18=250) :
    Slack x=10 ∧ ((N x 20=2 ∧ N x 22=2 ∧ N x 14+14=S x) ∨ (N x 20=6 ∧ N x 22=0 ∧ N x 14+12=S x)) := by
  have t := masks250 g n;have : Slack x ≠ 0 := zeroGone g n;have := scoreNoLast g;omega

end A25.EvenCase