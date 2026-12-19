import LeapsInBounds.Proofs.A25.EightBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma fullBill (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (l : lightBank x a u) (m : (bank x a u).card=28)
    (bound : (∑ i ∈ bank x a u, ticketBill x a u i)<30) :
    20 ≤ (∑ i ∈ bank x a u, ticketBill x a u i) ∧ 36 ≤ ∑ i ∈ bank x a u, tally x a u i := by
  obtain ⟨F,b,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have h : ∑ C ∈ F, C.card ≤ 28 := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne),← m]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have f := sum_le_sum_of_subset_of_nonneg (f:=ticketBill x a u) incl fun i _ _ => (billPos g a u i).1
  have y := sum_le_sum_of_subset_of_nonneg (f:=tally x a u) incl fun i _ _ => le_trans (billPos g a u i).1 (billPos g a u i).2
  rw [sum_biUnion dis] at f y
  have bill (C : Finset I) (hc : C ∈ F) (c : C.card=6) : 10 ≤ ∑ i ∈ C, ticketBill x a u i := by
    obtain ⟨w,z⟩ := (q C hc).2.2
    exact (shardBill g short hu z l c m).2
  have quota (C : Finset I) (hc : C ∈ F) : (if C.card=6 then (10:ℤ) else 0) ≤ ∑ i ∈ C, ticketBill x a u i := by
    split
    · exact bill C hc (by assumption)
    exact sum_nonneg fun i _ => (billPos g a u i).1
  have cut := (sum_le_sum quota).trans f;rw [← sum_filter,sum_const,nsmul_eq_mul] at cut
  have total : ∑ C ∈ F, (C.card:ℤ) ≤28 := by exact_mod_cast h
  have top (C : Finset I) (hc : C ∈ F) : 8 ≤ (C.card:ℤ)+(if C.card=6 then (2:ℤ) else 0) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;have := shardGap g hu z l;split <;> omega
  have v (C : Finset I) (hc : C ∈ F) : C.card≤8 := by
    have t := single_le_sum (f:=fun A : Finset I => (A.card:ℤ)+(if A.card=6 then (2:ℤ) else 0)-8)
      (fun A ha => sub_nonneg.mpr (top A ha)) hc
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b] at t
    split at t <;> omega
  have k (C : Finset I) (hc : C ∈ F) : 16 ≤ (C.card:ℤ)+(∑ i ∈ C, tally x a u i) := by
    obtain ⟨_,_,w,z⟩ := q C hc
    rcases shardGap g hu z l with e|e
    · have t := (bill C hc e).trans (sum_le_sum (fun i _ => (billPos g a u i).2));omega
    have := eightBill g short hu z l (by have := v C hc;omega);omega
  have t := sum_le_sum k;rw [sum_add_distrib,sum_const,nsmul_eq_mul,b] at t
  have z := sum_le_sum top;rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b] at z
  exact ⟨by omega,le_trans (show 36 ≤ ∑ C ∈ F, ∑ i ∈ C, tally x a u i by omega) y⟩

end A25.EvenCase
