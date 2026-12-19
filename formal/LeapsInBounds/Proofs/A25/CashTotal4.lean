import LeapsInBounds.Proofs.A25.CashJoint4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {K L T C M P Q : ℤ}
theorem cashPressure (g : Good x) (p : CashPlan (parityCount x) L T C M P Q) :
    1592*parityCount x+2*funds x*(L-funds x)+C*N x 20+M*N x 22+P*circ x+
      2*Q*(∑ i, zen x i)+400*(∑ i, freshCost x i) ≤
      2*(28*parityCount x+76+L)*N x 14+T*Slack x := by
  have h := sum_le_sum (s:=univ) fun i _ => cashPrices g p i
  simp only [sum_add_distrib,← mul_sum] at h
  have m (f : I → ℤ) : (∑ i, f (mate x i))=∑ i, f i := by have := pairSum g f;rw [sum_add_distrib,two_mul] at this;exact add_left_cancel this
  rw [m (cashes x),m (tollW x),m (zen x),m (freshCost x),m (deg x 14),m (tollG x)] at h
  change 28*((∑ i, cashes x i)+∑ i, cashes x i)+L*(funds x+funds x)+C*N x 20+M*N x 22+P*circ x+
      Q*((∑ i, zen x i)+∑ i, zen x i)+200*((∑ i, freshCost x i)+∑ i, freshCost x i) ≤
      (28*parityCount x+76+L)*(N x 14+N x 14)+((∑ i, tollG x i)+∑ i, tollG x i)+T*Slack x at h
  linarith only [h,cashTotal g,rayBound g 5,flatGrid g]
lemma cashSide (g : Good x) (i : I) :
    0 ≤ freshCost x i ∧ 2*freshCost x i+deg x 20 i+(zen x i+zen x (mate x i)) ≤ slackV x i+crown x i ∧
    (Slack x ≤ 6 → slackV x i+5*crown x i ≤ 2*freshCost x i+5*deg x 20 i) := by
  rcases matchCases x i with ⟨m,z⟩|e
  · have := slackSolo z m;have := defPos4 g i;have := slackLe g i
    simp only [freshCost,m,ite_true,zen,crown,Dself,show ¬ (0:ℤ)=20 by decide,false_and,ite_false];split_ifs <;> omega
  have n : mate x i≠i := by intro t;rw [t,Dself] at e;omega
  simp only [freshCost,ite_eq_right n,zen,crown,invM g,Dsymm x (mate x i) i]
  rcases farKind g e with t|t
  · have := slack20 g t;have := (biasedFar g t).1;have := fiveTips20 g t
    have := (biasedFar g (show D x (mate x i) i=20 by rw [Dsymm,t])).1
    have := deg_nn x 18 i;have := deg_nn x 18 (mate x i)
    simp only [t,true_and];split_ifs <;> omega
  have := slack22 g t;simp only [t,show ¬ (22:ℤ)=20 by decide,false_and,ite_false];omega
lemma cashSides (g : Good x) :
    0 ≤ (∑ i, freshCost x i) ∧ 0 ≤ (∑ i, zen x i) ∧
    2*(∑ i, freshCost x i)+N x 20+2*(∑ i, zen x i) ≤ Slack x+circ x ∧
    (Slack x ≤ 6 → Slack x+5*circ x ≤ 2*(∑ i, freshCost x i)+5*N x 20) := by
  have a := sum_le_sum (s:=univ) fun i _ => (cashSide g i).2.1
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,pairSum g,sum_add_distrib] at a
  refine ⟨sum_nonneg fun i _ => (cashSide g i).1,sum_nonneg fun i _ => zenNN x i,a,?_⟩
  intro s;have b := sum_le_sum (s:=univ) fun i _ => (cashSide g i).2.2 s
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at b;exact b

end A25.EvenCase