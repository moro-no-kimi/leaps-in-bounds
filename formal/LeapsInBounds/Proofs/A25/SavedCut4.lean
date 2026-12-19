import LeapsInBounds.Proofs.A25.RichPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

variable {T B : Finset I}
def savedCut (x : Code 54) (T B : Finset I) (v : I) :=
  max 0 (cutPrice x T B v - (if deg x 18 v ≤ 3 then 1 else 0))
lemma savedBound (x : Code 54) (T B : Finset I) (v : I) : savedCut x T B v ≤ cutPrice x T B v := by
  have := cutNN x T B v;unfold savedCut;split <;> omega
lemma savedStrict (x : Code 54) (T B : Finset I) (v : I) (d : deg x 18 v ≤ 3) (n : 0 < cutPrice x T B v) :
    savedCut x T B v < cutPrice x T B v := by unfold savedCut;rw [ite_eq_left d];omega
lemma savedSix (g : Good x) (hu : u=1 ∨ u= -1) (_m : (bank x a u).card=28) (l : lightBank x a u)
    (p : shard x a u C w) (c : C.card=6) (sub : C ⊆ T) :
    2*((((bank x a u)ᶜ ∩ T).card):ℤ) ≤ 42+∑ z ∈ C, savedCut x T (bank x a u) z := by
  let B := bank x a u
  have b0 (z : I) (hz : z ∈ C) : 2*(∑ v ∈ Bᶜ ∩ T, (E x 18 z v+E x 14 z v)) ≤ 7+savedCut x T B z := by
    have t := midSixRow g (p.sub hz) (smallBankLine g hu p l c hz)
    have h (v : I) (hv : v ∈ B) : E x 14 z v ≤ if v ∈ T then E x 14 z v else 0 := by
      split
      · exact le_rfl
      rename_i y
      have e := shardWall g hu p hv (fun h => y (sub h)) hz
      have n : v≠z := by intro k;subst v;exact y (sub hz)
      rw [gap,ite_eq_right n,Dsymm] at e;unfold E;split <;> omega
    have q := sum_le_sum h;rw [← sum_filter,filter_mem_eq_inter] at q
    have y := sum_le_sum_of_subset_of_nonneg (f:=E x 18 z) (show Bᶜ ∩ T ⊆ Bᶜ from inter_subset_left) (fun _ _ _ => eNonneg _ _ _ _)
    have r : (∑ v ∈ B, E x 14 z v)+(∑ v ∈ Bᶜ, E x 14 z v)=deg x 14 z := sum_add_sum_compl _ _
    have s : (∑ v ∈ B ∩ T, E x 14 z v)+(∑ v ∈ Bᶜ ∩ T, E x 14 z v)=∑ v ∈ T, E x 14 z v := by
      rw [← sum_union (by exact disjoint_left.mpr fun z a b => mem_compl.mp (mem_inter.mp b).1 (mem_inter.mp a).1)]
      congr 1;ext v;simp;tauto
    unfold outTokens offCost exit14 at t;rw [sum_add_distrib] at t;apply le_trans _ (add_le_add le_rfl (le_max_right _ _));unfold cutPrice;rw [sum_add_distrib]
    linarith! only [s,t,r,q,y]
  have o (v : I) (hv : v ∈ Bᶜ ∩ T) : 1 ≤ ∑ z ∈ C, (E x 18 z v+E x 14 z v) := by
    have f := mem_compl.mp (mem_inter.mp hv).1
    rw [sum_congr rfl (fun z _ => by rw [Esymm x 18 z v,Esymm x 14 z v])]
    apply tokenSum g;rw [uniformLine g hu p l c,ite_eq_right (show v∉C from fun r => f (p.sub r)),ite_eq_right f]
  have t := sum_le_sum o;rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at t
  have h := sum_le_sum b0;rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,c] at h
  norm_num at h;linarith! only [t,h]


end A25.EvenCase
