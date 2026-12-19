import LeapsInBounds.Proofs.A25.GlassCost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma glassFresh (g : Good x) :
    (∑ i, zen x i)+circ x ≤ N x 20 ∧
    (∑ i, residualD x i) ≤ (∑ i, freshCost x i) ∧
    Slack x ≤ 2*(∑ i, freshCost x i)+5*(N x 20-circ x) ∨ 4 ≤ Loose x := by
  by_cases h : 4 ≤ Loose x
  · exact .inr h
  left
  have r (i : I) (_ : i ∈ univ) : zen x i+crown x i ≤ deg x 20 i ∧ residualD x i ≤ freshCost x i ∧
      slackV x i ≤ 2*freshCost x i+5*(deg x 20 i-crown x i) := by
    rcases matchCases x i with ⟨m,z⟩|e
    · have y : loose x i ≤ Loose x := single_le_sum (f:=loose x) (fun j _ => looseNN g j) (mem_univ i)
      have := slackSolo z m;have := defPos4 g i
      simp only [loose,freshCost,m,ite_true,crown,zen,Dself,show ¬(0:ℤ)=20 by decide,false_and,ite_false] at y ⊢
      unfold residualD deficit at *;split_ifs at * <;> omega
    have n : mate x i≠i := by intro t;rw [t,Dself] at e;omega
    simp only [freshCost,ite_eq_right n,(farTired g e).1,zen,crown]
    rcases farKind g e with t|t
    · have := slack20 g t;have := (biasedFar g t).1;have := fiveTips20 g t
      have := (biasedFar g (show D x (mate x i) i=20 by rw [Dsymm,t])).1
      have := deg_nn x 18 i;have := deg_nn x 18 (mate x i)
      simp only [t,true_and];split_ifs <;> omega
    have := slack22 g t;simp only [t,show ¬ (22:ℤ)=20 by decide,false_and,ite_false];omega
  have a := sum_le_sum (s:=univ) fun i hi => (r i hi).1
  have b := sum_le_sum (s:=univ) fun i hi => (r i hi).2.2
  rw [sum_add_distrib] at a;rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at b
  exact ⟨a,sum_le_sum fun i hi => (r i hi).2.1,b⟩
lemma glassZero (g : Good x) : (∑ i, zen x i)+circ x ≤ N x 20 := by
  unfold N circ;rw [← sum_add_distrib];apply sum_le_sum;intro i hi
  have := (crownFit g i).2
  by_cases e : D x i (mate x i)=20
  · have := (biasedFar g (show D x (mate x i) i=20 by rw [Dsymm,e])).1
    have := slack20 g e;simp only [zen,crown,e,true_and];split_ifs <;> omega
  rw [zen,ite_eq_right (fun t => e t.1)];omega
lemma glassGrid (g : Good x) (h : 2*S x+(parityCount x-11)^2=64) : missing x=0 := by
  have y := gridBudget g;rw [flatGrid g] at y;omega

end A25.EvenCase
