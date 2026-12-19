import LeapsInBounds.Proofs.A25.SevenFee4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

noncomputable def loose (x : Code 54) (i : I) := if mate x i=i then deficit x i-residualD x i else 0
noncomputable def Loose (x : Code 54) := ∑ i, loose x i
noncomputable def Lit (x : Code 54) := ∑ i, ∑ a, ev x a*ray x i a
lemma looseNN (g : Good x) (i : I) : 0 ≤ loose x i := by
  have := residualLe g i;unfold loose;split <;> omega
lemma looseRow (g : Good x) (i : I) :
    2*loose x i+2*residualD x i+2*(zen x i+zen x (mate x i)) ≤ slackV x i ∧
    2*loose x i+2*residualD x i+deg x 20 i-crown x i ≤ slackV x i := by
  rcases matchCases x i with ⟨m,z⟩|e
  · have := slackSolo z m;have := crown01 x i
    simp only [loose,m,ite_true,zen,Dself,show ¬ (0:ℤ)=20 by decide,false_and,ite_false];omega
  have n : mate x i≠i := by intro t;rw [t,Dself] at e;omega
  have := (farTired g e).1;have := (crownFit g i).1;have := (slackRow g i).1
  simp only [loose,ite_eq_right n,zen,invM g,Dsymm x (mate x i) i]
  rcases farKind g e with t|t
  · have := slack20 g t;have := (biasedFar g t).1
    have := (biasedFar g (show D x (mate x i) i=20 by rw [Dsymm,t])).1
    simp only [t,true_and];split_ifs <;> omega
  simp only [t,show ¬ (22:ℤ)=20 by decide,false_and,ite_false];omega
lemma looseSum (g : Good x) : 0 ≤ Loose x ∧
    2*Loose x+2*(∑ i, residualD x i)+4*(∑ i, zen x i) ≤ Slack x ∧
    2*Loose x+2*(∑ i, residualD x i)+N x 20-circ x ≤ Slack x := by
  have y := sum_le_sum (s:=univ) fun i _ => (looseRow g i).1
  have z := sum_le_sum (s:=univ) fun i _ => (looseRow g i).2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g] at y
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at z
  refine ⟨sum_nonneg fun i _ => looseNN g i,?_,z⟩
  change 2*Loose x+2*(∑ i, residualD x i)+2*(2*(∑ i, zen x i)) ≤ Slack x at y;omega
lemma looseBounds (g : Good x) (p : N x 14+parityCount x < 35) :
    4*Lit x ≤ parityCount x*Loose x ∧ (9 ≤ parityCount x → 5*Lit x ≤ parityCount x*Loose x) ∧
    (Loose x ≤ 3 → 2*Lit x ≤ Loose x) ∧ (Loose x ≤ 4 → 4*Lit x ≤ 7*Loose x) := by
  have h (i : I) (_ : i ∈ univ) :
      let v := ∑ a, ev x a*ray x i a
      4*v ≤ parityCount x*loose x i ∧ (9 ≤ parityCount x → 5*v ≤ parityCount x*loose x i) ∧
      (Loose x ≤ 3 → 2*v ≤ loose x i) ∧ (Loose x ≤ 4 → 4*v ≤ 7*loose x i) := by
    have t : loose x i ≤ Loose x := single_le_sum (f:=loose x) (fun j _ => looseNN g j) (mem_univ i)
    have z := mul_nonneg (show 0 ≤ parityCount x by have := activeRange g;omega) (looseNN g i)
    dsimp only;unfold ray;rw [tollRay,ite_eq_left p]
    by_cases l : mate x i=i ∧ 2≤deficit x i
    · simp only [ite_eq_left l];have y := blindUpper g i;dsimp only at y
      have a : residualD x i=0 := by have := l.2;unfold deficit at this;unfold residualD;split <;> omega
      rw [a,sub_zero,sub_zero] at y
      rw [loose,ite_eq_left l.1,a,sub_zero] at t ⊢
      change 4*blindMass x i ≤ _ ∧ _
      have q : deficit x i ≤ 3 → 2*blindMass x i ≤ deficit x i := by
        intro b;have := l.2;have z := blindOne g (i:=i) (by unfold deficit at b;omega)
        have w : blindMass x i ≤ ∑ a, blind x i a := sum_le_sum fun a _ => (blindCell x i a).2.2
        omega
      unfold blindMass at *;omega
    simp only [ite_eq_right l,mul_zero,sum_const_zero];have := looseNN g i;omega
  unfold Lit Loose;refine ⟨?_,?_,?_,?_⟩
  · rw [mul_sum,mul_sum];exact sum_le_sum fun i hi => (h i hi).1
  · intro k;rw [mul_sum,mul_sum];exact sum_le_sum fun i hi => (h i hi).2.1 k
  · intro k;rw [mul_sum];exact sum_le_sum fun i hi => (h i hi).2.2.1 k
  intro k;rw [mul_sum,mul_sum];exact sum_le_sum fun i hi => (h i hi).2.2.2 k

end A25.EvenCase
