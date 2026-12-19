import LeapsInBounds.Proofs.A25.BlueHalf4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 450000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

noncomputable def blueCut (x : Code 54) (a : J) (u : ℤ) (i : I) := if i ∈ bank x a u then blueFee x a u i else 0
lemma blueRow (g : Good x) (a : J) (u : ℤ) (i : I) :
    blueCut x a u i+blueCut x a u (mate x i)+4*(zen x i+zen x (mate x i))+4*loose x i ≤
      4*slackV x i+4*crown x i+4*deg x 22 i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · obtain ⟨a0,_,c0⟩ := slackSolo z r;have d := cap18 g i
    rw [a0,c0]
    simp only [blueCut,blueFee,zen,loose,crown,r,Dself,ite_true,show ¬ (0:ℤ)=20 by decide,false_and,ite_false]
    rw [ite_eq_right (by omega : ¬ (20 ≤ (0:ℤ) ∧ i ∈ bank x a u))]
    unfold deficit residualD tired;split_ifs <;> omega
  have y : blueCut x a u i+blueCut x a u (mate x i) ≤ 4 := by
    have f : 20 ≤ D x (mate x i) i := by rw [Dsymm];exact e
    simp only [blueCut,blueFee,invM g,e,f,true_and,(farTired g e).2,(farTired g f).2]
    split_ifs <;> omega
  have n : mate x i≠i := by intro t;rw [t,Dself] at e;omega
  rw [loose,ite_eq_right n]
  rcases farKind g e with t|t
  · have := cashSide g i;have := slack20 g t;omega
  have := slack22 g t;have := crown01 x i
  simp only [zen,invM g,Dsymm x (mate x i) i,t,show ¬ (22:ℤ)=20 by decide,false_and,ite_false];omega
lemma blueTotal (g : Good x) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, bluePay x a u i)+4*(∑ i, zen x i)+2*Loose x ≤ N x 14+2*Slack x+2*circ x+2*N x 22 := by
  have y := sum_le_sum (s:=univ) fun v _ => blueRow g a u v
  rw [sum_add_distrib,sum_add_distrib,pairSum g,← mul_sum,pairSum g,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at y
  have t : (∑ i, blueCut x a u i)=(∑ i ∈ bank x a u, blueFee x a u i) := by
    unfold blueCut;rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [t] at y
  have q := offBound x a u
  change 2*(∑ i ∈ bank x a u, blueFee x a u i)+4*(2*(∑ i, zen x i))+4*Loose x ≤ 4*Slack x+4*circ x+4*N x 22 at y
  unfold bluePay;rw [sum_add_distrib];omega
theorem blueLight (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u) :
    30 ≤ N x 14+(∑ i, residualD x i) ∨
    52+4*(∑ i, zen x i)+2*Loose x ≤ N x 14+2*Slack x+2*circ x+2*N x 22 := by
  have h := dearPack g hu l m (sixPay x a u) (bluePay x a u) (sixNN x a u) (fun i => (bluePos g a u i).2.2.1) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1) (fun _ _ => blueNormal g hu l m)
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have z := offBound x a u;have := blueTotal g a u
  unfold sixPay at h;rw [sum_add_distrib] at h;omega

end A25.EvenCase