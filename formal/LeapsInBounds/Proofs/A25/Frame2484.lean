import LeapsInBounds.Proofs.A25.SlimCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma frame248 (g : Good x) :
    (Slack x=4 ∧ N x 20+2*N x 22=8) ∨
    (Slack x=14 ∧ N x 20=6 ∧ N x 22=0 ∧ ((parityCount x=9 ∧ N x 14≤12) ∨ (parityCount x=11 ∧ N x 14≤14))) := by
  have n := fix248 g
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have := extraFar g;have := twoFarPairs g;have := (parity54 g).2;have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  obtain ⟨f,z,d,w⟩ := cashSides g
  have := (show 0 ≤ N x 14 from sum_nonneg fun i _ => deg_nn x 14 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := looseSum g;have := plainZen g
  rcases active713 g with k|k|k|k
  · have := cashSeven g k;have := plain g k (T:=16) (by omega);omega
  · have := cash9 g k;have := plain g k (T:=16) (by omega);omega
  · have := cash11 g k;have := plain g k (T:=18) (by omega);omega
  have := cash13 g k;have := plain g k (T:=21) (by omega);omega
lemma wide248 (g : Good x) (s : Slack x=14) (a : N x 20=6) (m : N x 22=0)
    (k : (parityCount x=9 ∧ N x 14≤12) ∨ (parityCount x=11 ∧ N x 14≤14)) : False := by
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := smallCrowns g (by omega);have := looseSum g;have := plainZen g;have := (cashSides g).2.1
  have r := looseBounds g (by omega);have l := blueDouble g;have := blueAlternative g
  rcases k with ⟨k,b⟩|⟨k,b⟩ <;> rw [k] at r <;> omega

end A25.EvenCase
