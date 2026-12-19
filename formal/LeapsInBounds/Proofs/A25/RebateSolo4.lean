import LeapsInBounds.Proofs.A25.RebateShard4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma soleBankRebate (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (z : (∑ i, residualD x i)=0) (s : (∑ v ∈ bank x a u, shut x a u v) ≤ 1) :
    20 ≤ ∑ v ∈ bank x a u, rebate x a u v := by
  obtain ⟨F,n,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have d := card_le_card incl;rw [card_biUnion dis] at d
  have v : ∑ C ∈ F, (C.card:ℤ) ≤ ((bank x a u).card:ℤ) := by exact_mod_cast d
  have k := sum_le_sum_of_subset_of_nonneg (f:=shut x a u) incl fun i _ _ => shutNN x a u i
  have y := sum_le_sum_of_subset_of_nonneg (f:=rebate x a u) incl fun i _ _ => rebateNN x a u i
  rw [sum_biUnion dis] at k y;simp only [id_eq] at k y
  have h := sum_le_sum (s:=F) (fun C hc => rebateShard g hu (Classical.choose_spec (q C hc).2.2) m z)
  have e (C : Finset I) (_ : C ∈ F) : (if 10 ≤ (∑ i ∈ C, rebate x a u i) then (10:ℤ) else 0) ≤ ∑ i ∈ C, rebate x a u i := by
    split;assumption;exact sum_nonneg fun i _ => rebateNN x a u i
  have t := (sum_le_sum e).trans y
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,n] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul] at t
  omega

lemma soloNoMark (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (z : (∑ v, residualD x v)=0) (s : (∑ v ∈ bank x a u, shut x a u v) ≤ 1) (b : N x 14=20)
    (hi : i ∈ bank x a u) (d : deg x 18 i ≤ 3) : deg x 14 i=0 := by
  by_contra w
  have e : rebate x a u i<sixPay x a u i := by
    have := deg_nn x 14 i;have := residualNN x i;have := (exitPos x a u i).1
    unfold rebate;rw [ite_eq_left d];unfold sixPay offCost;omega
  have t := (soleBankRebate g hu m z s).trans_lt (sum_lt_sum (fun v _ => rebateLe x a u v) ⟨i,hi,e⟩)
  have o := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) fun i _ _ => residualNN x i
  have := offBound x a u
  unfold sixPay at t;rw [sum_add_distrib] at t;omega

end A25.EvenCase