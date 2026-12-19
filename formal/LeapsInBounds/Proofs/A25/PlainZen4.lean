import LeapsInBounds.Proofs.A25.PlainCash4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma plainZenRow (g : Good x) (i : I) :
    2*loose x i+2*residualD x i+deg x 20 i+(zen x i+zen x (mate x i)) ≤ slackV x i+crown x i ∧
    2*loose x i+2*residualD x i+crown x i+3*(zen x i+zen x (mate x i)) ≤ slackV x i+deg x 20 i := by
  rcases matchCases x i with ⟨m,z⟩|e
  · have := slackSolo z m
    simp only [loose,m,ite_true,zen,crown,Dself,show ¬ (0:ℤ)=20 by decide,false_and,ite_false];omega
  have n : mate x i≠i := by intro t;rw [t,Dself] at e;omega
  have := (farTired g e).1
  simp only [loose,ite_eq_right n,zen,crown,invM g,Dsymm x (mate x i) i]
  rcases farKind g e with t|t
  · have := slack20 g t;have := (biasedFar g t).1;have := fiveTips20 g t
    have := (biasedFar g (show D x (mate x i) i=20 by rw [Dsymm,t])).1
    have := deg_nn x 18 i;have := deg_nn x 18 (mate x i)
    simp only [t,true_and];split_ifs <;> omega
  have := slack22 g t;simp only [t,show ¬ (22:ℤ)=20 by decide,false_and,ite_false];omega
lemma plainZen (g : Good x) :
    2*Loose x+2*(∑ i, residualD x i)+N x 20+2*(∑ i, zen x i) ≤ Slack x+circ x ∧
    2*Loose x+2*(∑ i, residualD x i)+circ x+6*(∑ i, zen x i) ≤ Slack x+N x 20 := by
  have a := sum_le_sum (s:=univ) fun i _ => (plainZenRow g i).1
  have b := sum_le_sum (s:=univ) fun i _ => (plainZenRow g i).2
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,pairSum g,sum_add_distrib] at a
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,sum_add_distrib] at b
  refine ⟨a,?_⟩
  change 2*Loose x+2*(∑ i, residualD x i)+circ x+3*(2*∑ i, zen x i) ≤ Slack x+N x 20 at b;omega
lemma plainNarrow (g : Good x) (s : Slack x≤2) (n : 0<N x 22)
    (h : N x 14+(∑ i, residualD x i)<34) (e : N x 14+2*Slack x+2*N x 20+2*N x 22<54) :
    2*parityCount x ≤ 2+3*N x 22 ∧ (N x 14+parityCount x<35 → 2*parityCount x ≤ 3*N x 22) := by
  have := rentSingle g n h e;have t := rayTotal g (by omega);have := (cashSides g).2.1
  have := sum_nonneg (s:=univ) fun v _ => sum_nonneg (s:=univ) fun a _ => rayNN x v a
  change 0 ≤ ∑ v, rays x v at this
  unfold tollRay at t;split at t <;> omega

end A25.EvenCase
