import LeapsInBounds.Proofs.A25.ClipEight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


noncomputable def clipBill (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  if i ∈ bank x a u then clipFee x a u i+matched x i else 0
lemma clipInc (g : Good x) (a : J) (u : ℤ) (i : I) :
    clipBill x a u i+clipBill x a u (mate x i) ≤ 5*slackV x i+5*matched x i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have v := slackSolo z r;have := (slackRow g i).1;have := (slackRow g i).2.2
    rw [r];unfold clipBill clipFee matched;rw [r,Dself];split_ifs <;> omega
  generalize h : mate x i=j at *
  have f : 20 ≤ D x j i := by rw [Dsymm];exact e
  have := (slackRow g i).1;obtain ⟨d,b⟩ := markedPay g e;have v := (markedPay g f).1
  have := deg_nn x 14 i;have := deg_nn x 14 j
  unfold clipBill;rw [d,v]
  by_cases hi : i ∈ bank x a u
  · rw [ite_eq_left hi];by_cases hj : j ∈ bank x a u
    · rw [ite_eq_left hj];have := (clipTwin g hi hj e).2;omega
    rw [ite_eq_right hj,clipFee,h,ite_eq_right (by tauto : ¬(20 ≤ D x i j ∧ j ∈ bank x a u)),(farTired g e).2];omega
  rw [ite_eq_right hi,clipFee,matchEq g f,ite_eq_right (by tauto : ¬(20 ≤ D x j i ∧ i ∈ bank x a u)),(farTired g f).2];split <;> omega
lemma matchedTotal (x : Code 54) : (∑ i, matched x i)=N x 20+N x 22 := by unfold matched;rw [sum_add_distrib];rfl
lemma clipTotal (g : Good x) (a : J) (u : ℤ) :
    2*((∑ v ∈ bank x a u, clipPay x a u v)+loadBank x a u) ≤ 2*N x 14+5*Slack x+5*(N x 20+N x 22) := by
  have t := sum_le_sum (s:=univ) fun i _ => clipInc g a u i
  rw [pairSum g,sum_add_distrib,← mul_sum,← mul_sum,matchedTotal] at t
  change 2*(∑ i : I, clipBill x a u i) ≤ 5*Slack x+5*(N x 20+N x 22) at t
  unfold clipBill at t;rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib] at t
  have := offBound x a u;unfold clipPay loadBank;rw [sum_add_distrib];omega

theorem pinIncidence (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28) :
    30+2*loadBank x a u ≤ N x 14+2*Slack x ∨
    104+2*loadBank x a u ≤ 2*N x 14+5*Slack x+5*(N x 20+N x 22) := by
  have t := pinPack g hu l m (costPin x a u) (clipPay x a u) (10-skipped x a u)
    (pinNN x a u) (fun i => (clipPos g a u i).2.2) (by rintro C ⟨c,w,p⟩;exact pinSix g hu m l p c) (fun _ _ => clipNormal g hu l m)
  have := pinSum g a u;have := clipTotal g a u;omega

end A25.EvenCase