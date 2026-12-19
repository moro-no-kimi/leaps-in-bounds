import LeapsInBounds.Proofs.A25.SlimBlue4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma freshLoose (g : Good x) (s : Slack x ≤ 6) :
    (∑ i, freshCost x i) = Loose x+(∑ i, residualD x i) := by
  unfold Loose;rw [← sum_add_distrib];apply sum_congr rfl;intro i hi
  rcases matchCases x i with ⟨r,z⟩|e
  · have := slackLe g i;have := (slackSolo z r).1
    simp only [freshCost,loose,r,ite_true,ite_eq_left (by omega : deficit x i≤3)];omega
  have n : mate x i≠i := by intro t;rw [t,Dself] at e;omega
  simp [freshCost,loose,n,(farTired g e).1]
lemma slim242 (g : Good x) (n : N x 18=242) :
    Slack x=6 ∧ N x 20+2*N x 22=10 ∧ N x 22≤2 ∧
    ((parityCount x=7 ∧ N x 22=0 ∧ N x 14≤20) ∨
     (parityCount x=9 ∧ N x 14+N x 22≤26) ∨
     (parityCount x=11 ∧ N x 14+N x 22≤28 ∧ 224*circ x+400*(∑ i, freshCost x i) ≤ 1540+832*N x 22)) := by
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have := extraFar g;have := twoFarPairs g;have := (parity54 g).2;have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  obtain ⟨f,z,d,w⟩ := cashSides g
  have := (show 0 ≤ N x 14 from sum_nonneg fun i _ => deg_nn x 14 i)
  rcases active713 g with k|k|k|k
  · have := cashSeven g k;omega
  · have h := cash9 g k
    have s : Slack x=6 := by omega
    have p : MildPlan (parityCount x) 30 425 90 962 0 0 := by unfold MildPlan;omega
    have l := mildLower g (by omega) p h.1;rw [k] at l;norm_num at l;omega
  · have h := cash11 g k
    have s : Slack x=6 := by omega
    have p : MildPlan (parityCount x) 32 490 212 1244 0 0 := by unfold MildPlan;omega
    have l := mildLower g (by omega) p h.1;rw [k] at l;norm_num at l;omega
  have := cash13 g k;omega

end A25.EvenCase
