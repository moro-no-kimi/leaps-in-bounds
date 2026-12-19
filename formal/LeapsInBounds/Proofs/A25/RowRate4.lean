import LeapsInBounds.Proofs.A25.GateResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma rowRate (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) 
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j))  :
    ∑ k ∈ C, rateF F k*gap x i k=if i ∈ bank x a u then 6*rateF F i*(if i ∈ C then 1 else 0) else 6 := by
  let W := ∑ j, w j
  have q : W*(∑ j ∈ C, rateF F j*gap x i j)=12*(∑ j, w j*gap x i j) := by
    rw [← sum_subset (f:=fun j => w j*gap x i j) (subset_univ C) (fun j _ hj => by rw [p.off hj,zero_mul]),mul_sum,mul_sum]
    apply sum_congr rfl;intro j hj;rw [← mul_assoc,← mul_assoc,z j hj,mul_comm W]
  apply mul_left_cancel₀ (show W≠0 from ne_of_gt p.mass)
  rw [q];unfold W;by_cases h : i ∈ bank x a u
  · rw [ite_eq_left h,shardInner g hu p h];split
    · rename_i r;linarith only [z i r]
    rename_i r;rw [p.off r];ring
  rw [ite_eq_right h];linarith only [shardOuter g hu p h]

lemma lonePaid (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (s : F ⊆ C)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (hj : j ∉ F)
    (e : D x j i=18) (q : ∀ k ∈ F, D x j k=18 → k=i) : paysHit x F F i j := by
  refine ⟨e,q,?_⟩
  have t := rowRate (i:=j) g hu p z
  rw [← add_sum_erase _ _ (s hi),show rateF F i=1 by simp [rateF,hi],gapAt18 e] at t
  by_contra! bad
  have even (k : I) (hk : k ∈ C.erase i) : 2 ∣ rateF F k*gap x j k := by
    by_cases v : k ∈ F
    · have h := bad k v
      have n : D x j k≠18 := fun l => ne_of_mem_erase hk (q k v l)
      have r : j≠k := by rintro rfl;exact hj v
      have m := g j k r
      have ne : i≠k := (ne_of_mem_erase hk).symm
      have := g i k ne;have := perimeter x j i k
      have y : D x j k=12 ∨ D x j k=16 ∨ D x j k=20 := by omega
      rw [rateF,ite_eq_left v,gap,ite_eq_right r]
      rcases y with f|f|f <;> rw [f] <;> decide
    rw [rateF,ite_eq_right v];exact dvd_mul_right _ _
  have := dvd_sum even;rw [rateF,ite_eq_right hj] at t;split_ifs at t <;> omega

end A25.EvenCase
