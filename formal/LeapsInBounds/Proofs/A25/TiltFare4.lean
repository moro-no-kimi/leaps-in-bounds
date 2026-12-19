import LeapsInBounds.Proofs.A25.FareTotal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

/-- A matched pair pays only where both rows are on the *majority* side. -/
lemma fareTilt (g : Good x) (e : 20 ≤ D x i j) (r : ℤ) (c : fare x i j=r) :
    8*fares x i=r*(4*activeSame x i j+H x i+H x j) := by
  have t (a : J) (_ : a ∈ univ) : 8*(pref x i a*tariff x i a)=
      r*(4*(if x i a=x j a then ev x a else 0)+X x i a*s x a+X x j a*s x a) := by
    rw [tariffFar g e,c];by_cases h : x i a=x j a
    · have l : X x i a=X x j a := by simp [X,h]
      rw [ite_eq_left (show a∈same x i j by simp [same,h]),ite_eq_left h,← l]
      linarith only [congrArg (fun y : ℤ => y*r) (prefEq g i a).1]
    have l : X x i a= -X x j a := by unfold X;cases s1:x i a <;> cases s2:x j a <;> simp [s1,s2] at h <;> decide
    rw [ite_eq_right (show a∉same x i j by simp [same,h]),ite_eq_right h,l];ring
  have h := sum_congr rfl t
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter] at h;exact h
lemma tightCost (g : Good x) (h : N x 18=230) (i : I) :
    15*(fares x i+fares x (mate x i))=80*jointWaste x i+8*(deficit x i+deficit x (mate x i)) := by
  obtain ⟨k,s,_⟩ := (rate230 g).2 h
  have l := sum_le_sum (s:=univ) fun a _ => tariffSite g a
  rw [← mul_sum,sum_comm] at l;change 32*parityCount x ≤ ∑ i, fares x i at l
  have v := single_le_sum (s:=univ) (f:=fun j => 80*jointWaste x j+8*(deficit x j+deficit x (mate x j))-15*(fares x j+fares x (mate x j)))
    (fun j _ => sub_nonneg.mpr ((tariffChecks g j).1 k.le)) (mem_univ i)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,wasteSum g,deficitSum4] at v
  exact le_antisymm ((tariffChecks g i).1 k.le) (by linarith! only [v,l,k,s,h])

end A25.EvenCase
