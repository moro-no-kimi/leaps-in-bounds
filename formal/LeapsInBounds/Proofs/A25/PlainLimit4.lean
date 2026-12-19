import LeapsInBounds.Proofs.A25.PlainZen4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma plain244 (g : Good x) (n : N x 18=244) :
    Slack x=12 ∧ N x 20+2*N x 22=8 ∧ N x 22≤2 ∧
    ((parityCount x=9 ∧ N x 14+N x 22≤16) ∨ (parityCount x=11 ∧ N x 14+N x 22≤18)) := by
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
  have := plainNarrow g
  have s : Slack x=2 ∨ Slack x=12 ∨ 22≤Slack x := by omega
  rcases active713 g with k|k|k|k
  · have := cashSeven g k;have := plain g k (T:=16) (by omega);omega
  · have := cash9 g k;have := plain g k (T:=16) (by omega);omega
  · have := cash11 g k;have := plain g k (T:=18) (by omega);omega
  have := cash13 g k;omega

end A25.EvenCase
