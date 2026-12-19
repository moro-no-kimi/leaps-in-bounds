import LeapsInBounds.Proofs.A25.LeafBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma leafMoney (g : Good x) (short : ∀ i j, D x i j<20) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, reserve x a u i) +8*leaves x (bank x a u)+(270-N x 18) ≤ S x := by
  have b := bankBudget short a u
  have h := sum_add_sum_compl (bank x a u) (deficit x);rw [deficitSum4] at h
  have t := sum_nonneg (s:=(bank x a u)ᶜ) fun i _ => defPos4 g i
  unfold reserve leaves;rw [sum_sub_distrib,sum_add_distrib,← mul_sum];linarith only [h,t,b]
lemma leafIn (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (l : leafBank x a u) (m : (bank x a u).card=28) : 1 ≤ leaves x (bank x a u) := by
  by_contra! n;apply noLight g short hu m.ge;intro i hi
  have v := single_le_sum (s:=bank x a u) (f:=leaf x) (fun i _ => leafNN x i) hi
  apply l i hi;unfold leaves at n;by_contra! d;rw [leaf,ite_eq_left (by omega)] at v;omega
lemma leafPack (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (l : leafBank x a u) (m : (bank x a u).card=28) : S x=32 ∧ 270-N x 18=4 := by
  obtain ⟨F,b,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have h : ∑ C ∈ F, C.card ≤ 28 := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne),← m]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  let R (C : Finset I) : ℤ := if C.card=6 ∧ leaves x C ≤ 1 then 1 else 0
  have size (C : Finset I) (hc : C ∈ F) : 16 ≤ 2*(C.card:ℤ)+4*R C+3*leaves x C := by
    obtain ⟨w,p⟩ := (q C hc).2.2
    have := leafFive g short hu p l
    have z := leafBalanced g short hu p l
    have := leafSeven g short hu p l
    have := leavesNN x C
    unfold R;split <;> omega
  have cost (C : Finset I) (hc : C ∈ F) : 10*R C ≤ ∑ i ∈ C, reserve x a u i := by
    obtain ⟨w,p⟩ := (q C hc).2.2
    unfold R;split
    · rename_i e;rw [mul_one];exact leafBill g short hu p l e.2 e.1 m
    rw [mul_zero];exact sum_nonneg fun _ _ => reserveNN g _ _ _
  have f := sum_le_sum_of_subset_of_nonneg (f:=reserve x a u) incl fun i _ _ => reserveNN g _ _ _
  have y := leavesMono x incl;unfold leaves at y;rw [sum_biUnion dis] at f y
  change (∑ C ∈ F, leaves x C) ≤ leaves x (bank x a u) at y
  have pay := (sum_le_sum cost).trans f;rw [← mul_sum] at pay
  have z := sum_le_sum size;rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,b] at z
  have t : (∑ C ∈ F, (C.card:ℤ)) ≤28 := by exact_mod_cast h
  have := leafIn g short hu l m;have := leafMoney g short a u
  have := leavesMono x (subset_univ (bank x a u));have := (scoreFloor g).1
  have := leafCount g short
  rcases (show leaves x (bank x a u)=1 ∨ leaves x (bank x a u)=2 by omega) with v|v
  · have b : 2 ≤ ∑ i ∈ F, R i := by omega
    omega
  have b : 1 ≤ ∑ i ∈ F, R i := by omega
  omega

end A25.EvenCase