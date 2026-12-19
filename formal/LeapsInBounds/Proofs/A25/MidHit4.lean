import LeapsInBounds.Proofs.A25.EdgeLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midFourHit (g : Good x) (hi : i ∈ C) (t : ∑ k ∈ C, gap x j k=4) (e : D x j i=18) :
    paysHit x C C i j := by
  rw [← add_sum_erase _ _ hi,gapAt18 e] at t
  have v (k : I) (hk : k ∈ C.erase i) : gap x j k≤1 := by
    have := single_le_sum (f:=gap x j) (fun v _ => gapNN g j v) hk;omega
  refine ⟨e,?_,?_⟩
  · intro k hk l;by_contra n;have := v k (mem_erase.mpr ⟨n,hk⟩);rw [gapAt18 l] at this;omega
  by_contra! h
  have l (k : I) (hk : k ∈ C.erase i) : gap x j k=0 := by
    have z := h k (mem_of_mem_erase hk);have w := v k hk
    by_cases n : j=k
    · simp [n,gap]
    have := lengths g j k n;unfold gap at w ⊢;rw [ite_eq_right n] at w ⊢;omega
  rw [sum_eq_zero l] at t;omega


lemma midHalfHit (g : Good x) (di : deg x 18 i=5) (l : lapse x a u i<2) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (b : F.card=4) (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) :
    ∃ j ∉ bank x a u, paysHit x C F i j := by
  obtain ⟨j,hj,e,t⟩ := weakSolo g di l hu p s b z hi
  rw [Dsymm] at e
  refine ⟨j,hj,e,t,?_⟩
  have l := halfLine g hu p s z (.inr hj)
  rw [← add_sum_erase _ _ (s hi),show rateF F i=1 by simp [rateF,hi],gapAt18 e] at l
  by_contra! h
  have even (k : I) (hk : k ∈ C.erase i) : 2 ∣ rateF F k*gap x j k := by
    by_cases a : k ∈ F
    · have b := h k (s a)
      have c : D x j k≠18 := fun r => ne_of_mem_erase hk (t k a r)
      have n : j≠k := by rintro rfl;exact hj (p.sub (s a))
      have y := single_le_sum (f:=fun v => rateF F v*gap x j v)
        (fun v _ => mul_nonneg (by unfold rateF;split <;> decide) (gapNN g j v)) hk
      rw [rateF,ite_eq_left a,one_mul,gap,ite_eq_right n] at y
      have := lengths g j k n
      have l : D x j k=12 ∨ D x j k=16 := by omega
      rw [rateF,ite_eq_left a,one_mul,gap,ite_eq_right n]
      rcases l with v|v <;> rw [v] <;> decide
    rw [rateF,ite_eq_right a];exact dvd_mul_right _ _
  have := dvd_sum even;omega


def offCost (x : Code 54) (a : J) (u : ℤ) (i : I) := deg x 14 i+exit14 x a u i
def tired (x : Code 54) (i : I) : ℤ := if deg x 18 i=5 then 0 else 1
lemma offNN (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ offCost x a u i := add_nonneg (deg_nn _ _ _) (exitPos x a u i).1
lemma tiredNN (x : Code 54) (i : I) : 0 ≤ tired x i := by unfold tired;split <;> decide
lemma offBound (x : Code 54) (a : J) (u : ℤ) : (∑ i ∈ bank x a u, offCost x a u i) ≤ N x 14 := by
  have h (j : I) (_ : j ∈ (bank x a u)ᶜ) : (∑ i ∈ bank x a u, E x 14 i j) ≤ deg x 14 j := by
    rw [sum_congr rfl (fun i _ => Esymm x 14 i j)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
  have t := sum_le_sum h;rw [sum_comm] at t
  unfold offCost exit14 N;rw [sum_add_distrib,← sum_add_sum_compl (bank x a u) (deg x 14)]
  exact add_le_add le_rfl t

end A25.EvenCase
