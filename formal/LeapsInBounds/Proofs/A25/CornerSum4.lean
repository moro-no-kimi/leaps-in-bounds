import LeapsInBounds.Proofs.A25.CornerPay4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

noncomputable def ch (x : Code 54) (a : J) (u : ℤ) (i : I) := if i ∈ bank x a u then surcharge x a u i else 0
lemma sharedCh (g : Good x) (a : J) (u : ℤ) (e : 20 ≤ D x i j) :
    ch x a u i+ch x a u j ≤ 8 ∧ (4 ≤ deg x 14 i+deg x 14 j → ch x a u i+ch x a u j ≤ 4) := by
  have f : 20 ≤ D x j i := by rw [Dsymm];exact e
  unfold ch surcharge
  rw [matchEq g e,matchEq g f,(farTired g e).2,(farTired g f).2]
  have := deg_nn x 14 i;have := deg_nn x 14 j
  by_cases p : i ∈ bank x a u <;> by_cases q : j ∈ bank x a u <;> simp only [p,q,e,f,ite_true,ite_false,and_self,true_and] <;> omega

lemma cornerRow (g : Good x) (a : J) (u : ℤ) (i : I) :
    ch x a u i+ch x a u (mate x i) ≤ 4*slackV x i+4*deg x 20 i+4*deg x 22 i := by
  rcases matchCases x i with ⟨m,z⟩|e
  · have := (slackRow g i).2.2;have t := slackSolo z m
    rw [m];unfold ch surcharge;rw [m,Dself,ite_eq_right (by omega : ¬(20 ≤ (0:ℤ) ∧ i ∈ bank x a u))]
    have := tiredNN x i;split <;> omega
  have t := sharedCh g a u e
  rcases farKind g e with y|y
  · have z := slack20 g y;have := (slackRow g i).1
    by_cases v : slackV x i=0
    · have := fivePrice g y (by omega);omega
    omega
  have := slack22 g y;have := fiveMarks g y;omega

lemma cornerTotal (g : Good x) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, cornerPay x a u i) ≤ N x 14+2*Slack x+2*N x 20+2*N x 22 := by
  have y := sum_le_sum (s:=univ) fun v _ => cornerRow g a u v
  rw [pairSum g,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at y
  have t : (∑ i, ch x a u i)=(∑ i ∈ bank x a u, surcharge x a u i) := by
    unfold ch;rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [t] at y
  have q := offBound x a u
  unfold cornerPay;rw [sum_add_distrib];unfold Slack N;linarith! only [y,q]

end A25.EvenCase
