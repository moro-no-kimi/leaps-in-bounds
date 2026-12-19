import LeapsInBounds.Proofs.A25.FareSolo4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma tariffChecks (g : Good x) (i : I) :
    (parityCount x ≤ 9 → 15*(fares x i+fares x (mate x i)) ≤ 80*jointWaste x i+8*(deficit x i+deficit x (mate x i))) ∧
    (parityCount x ≤ 11 → 5*(fares x i+fares x (mate x i)) ≤ 30*jointWaste x i+(deficit x i+deficit x (mate x i))) ∧
    (parityCount x ≤ 15 → 3*(fares x i+fares x (mate x i)) ≤ 24*jointWaste x i) := by
  rcases matchCases x i with ⟨l,z⟩|e
  · have h := seatsBound g i;have t := fareCalc _ _ _ _ _ (deg_nn x 14 i) (defPos4 g i) h.1 h.2 (fareSolo g z)
    rw [jointWaste,l,waste,solo x z];omega
  have h := fareJoint g e;unfold fareChecks at h;unfold jointWaste
  have y : 0 ≤ fares x i := sum_nonneg fun a _ => mul_nonneg (by unfold pref;split <;> decide) (tariffPos g i a)
  have z : 0 ≤ fares x (mate x i) := sum_nonneg fun a _ => mul_nonneg (by unfold pref;split <;> decide) (tariffPos g _ a)
  omega
theorem tariffPressure (g : Good x) :
    (parityCount x ≤ 9 → 20*parityCount x ≤ 10*S x-3*(270-N x 18)) ∧
    (parityCount x ≤ 11 → 160*parityCount x ≤ 90*S x-29*(270-N x 18)) ∧
    (parityCount x ≤ 15 → 4*parityCount x ≤ 3*S x-(270-N x 18)) := by
  have h := sum_le_sum (s:=univ) fun a _ => tariffSite g a
  rw [← mul_sum,sum_comm] at h;change 32*parityCount x ≤ ∑ i, fares x i at h
  refine ⟨?_,?_,?_⟩ <;> intro v
  · have t := sum_le_sum (s:=univ) fun i _ => (tariffChecks g i).1 v
    rw [← mul_sum,pairSum g,sum_add_distrib,← mul_sum,← mul_sum,wasteSum g,pairSum g,deficitSum4] at t;linarith! only [t,h]
  · have t := sum_le_sum (s:=univ) fun i _ => (tariffChecks g i).2.1 v
    rw [← mul_sum,pairSum g,sum_add_distrib,← mul_sum,wasteSum g,pairSum g,deficitSum4] at t;linarith! only [t,h]
  have t := sum_le_sum (s:=univ) fun i _ => (tariffChecks g i).2.2 v
  rw [← mul_sum,pairSum g,← mul_sum,wasteSum g] at t;linarith! only [t,h]
lemma activeRange (g : Good x) : 5 ≤ parityCount x ∧ parityCount x ≤ 15 ∧ parityCount x%2=1 := by
  have h := budget32 g;have := parity54 g;have := flatGrid g
  have u := straightRate g;have := flatTotals g
  have h1 : 4 ≤ parityCount x := by nlinarith only [h,show 2 ≤ S x by omega]
  have h2 : parityCount x ≤ 18 := by nlinarith only [h,show 2 ≤ S x by omega]
  have t := rentSum g (r:=6) (by decide) (by omega)
  by_cases l : 17 ≤ parityCount x
  · have z : S x ≤ 14 := by nlinarith only [l,h]
    omega
  omega
theorem rate230 (g : Good x) : 230 ≤ N x 18 ∧ (N x 18=230 → parityCount x=9 ∧ S x=30 ∧ missing x=0) := by
  have y := activeRange g;have h := budget32 g;have := parity54 g;have := tariffPressure g;have := scoreFloor g
  have := countEven x 18 (by decide);have b := gridBudget g;have := flatGrid g
  rcases (show parityCount x=5 ∨ parityCount x=7 ∨ parityCount x=9 ∨ parityCount x=11 ∨ parityCount x=13 ∨ parityCount x=15 by omega) with e|e|e|e|e|e <;> rw [e] at h b <;> norm_num at h b <;> omega

end A25.EvenCase