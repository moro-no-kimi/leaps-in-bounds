import LeapsInBounds.Proofs.A25.GlassFresh4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma glass246 (g : Good x) (n : N x 18=246) :
    Slack x=8 ∧ N x 20+2*N x 22=8 ∧ parityCount x≤11 ∧
    ((parityCount x=7 ∧ N x 14+N x 22≤16) ∨
     (parityCount x=9 ∧ N x 14+N x 22≤22) ∨ (parityCount x=11 ∧ N x 14+N x 22≤24)) := by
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
  · have := cashSeven g k;omega
  · have := cash9 g k;have := plain g k (T:=16) (by omega);by_cases y : N x 22=0 <;> omega
  · have := cash11 g k;have := plain g k (T:=18) (by omega);omega
  have := cash13 g k;omega

end A25.EvenCase