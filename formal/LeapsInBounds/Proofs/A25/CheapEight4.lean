import LeapsInBounds.Proofs.A25.BankChoice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

/-- In a regular counterexample the 28-row side with low 14-degree mass has an
indivisible eight-row support with at most three 14-incidences in the entire code. -/
theorem cheapEight (g : Good x) (d : N x 18=270) :
    ∃ a u C w, (u=1 ∨ u= -1) ∧ (bank x a u).card=28 ∧ atomBank x a C ∧
      shard x a u C w ∧ C.card=8 ∧ (∑ i ∈ C, deg x 14 i)<4 := by
  obtain ⟨a,u,hu,m,y⟩ := bankChoice g d
  have l := regularLight g d a u
  obtain ⟨F,b,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have h : ∑ C ∈ F, C.card ≤ 28 := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne),← m]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  have f : ∑ C ∈ F, (∑ i ∈ C, deg x 14 i) <24 := by
    rw [← sum_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne)]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun C hc => (q C hc).1)
      fun i _ _ => deg_nn x 14 i) y
  have bill (C : Finset I) (hc : C ∈ F) (c : C.card=6) : 8 ≤ ∑ i ∈ C, deg x 14 i := by
    obtain ⟨w,z⟩ := (q C hc).2.2
    have e := (shardBill g (regularShort g d) hu z l c m).1
    simp only [deficit,fun i => (regular54 g d i).1,sub_self,add_zero] at e;exact e
  have quota (C : Finset I) (hc : C ∈ F) : (if C.card=6 then (8:ℤ) else 0) ≤ ∑ i ∈ C, deg x 14 i := by
    split
    · exact bill C hc (by assumption)
    exact sum_nonneg fun i _ => deg_nn x 14 i
  have cut := sum_le_sum quota;rw [← sum_filter,sum_const,nsmul_eq_mul] at cut
  have total : ∑ C ∈ F, (C.card:ℤ) ≤28 := by exact_mod_cast h
  have top (C : Finset I) (hc : C ∈ F) : 8 ≤ (C.card:ℤ)+(if C.card=6 then (2:ℤ) else 0) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;have := shardGap g hu z l;split <;> omega
  have v (C : Finset I) (hc : C ∈ F) : C.card≤8 := by
    have t := single_le_sum (f:=fun A : Finset I => (A.card:ℤ)+(if A.card=6 then (2:ℤ) else 0)-8)
      (fun A ha => sub_nonneg.mpr (top A ha)) hc
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b] at t
    split at t <;> omega
  by_contra! bad
  have k (C : Finset I) (hc : C ∈ F) : 20 ≤ 2*(C.card:ℤ)+(∑ i ∈ C, deg x 14 i) := by
    obtain ⟨_,p,w,z⟩ := q C hc
    rcases shardGap g hu z l with e|e
    · have := bill C hc e;omega
    have := bad a u C w hu m p z (by have := v C hc;omega);omega
  have t := sum_le_sum k;rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,b] at t;omega

end A25.EvenCase
