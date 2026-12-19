import LeapsInBounds.Proofs.A25.RowRate4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma lineTip (g : Good x) (di : deg x 18 i=5)
    {j y : I} (e : D x i j=18) (t : D x i y=18) (n : k≠i)
    (v : j=k ∨ D x j k=18) (r : y=k ∨ D x y k=18) : j=y := by
  by_contra ne
  have h := starClean g i di j y e t ne
  rcases v with rfl|v <;> rcases r with rfl|r
  · exact ne rfl
  · rw [Dsymm] at r;omega
  · omega
  exact noLoneSquare g di e t ne n v r

lemma lineLimit (g : Good x) (di : deg x 18 i=5) {T : Finset I} (s : T ⊆ shell x i 18)
    (h : ∀ j ∈ T, ∃ k ∈ F.erase i, j=k ∨ D x j k=18) : T.card≤(F.erase i).card := by
  classical
  choose! k f q using h
  have e (j : I) (hj : j ∈ T) : D x i j=18 := (mem_filter.mp (s hj)).2
  apply card_le_card_of_injOn k f
  intro j hj y hy a
  have t := q y hy
  rw [← a] at t
  exact lineTip g di (e j hj) (e y hy)
    (ne_of_mem_erase (f j hj)) (q j hj) t



lemma twoPayments (g : Good x) (di : deg x 18 i=5) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (b : F.card=4) (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (y : I) :
    ∃ j ∈ Fᶜ, j≠y ∧ paysHit x F F i j := by
  classical
  by_contra! bad
  have h (j : I) (hj : j ∈ (shell x i 18).erase y) : ∃ k ∈ F.erase i, j=k ∨ D x j k=18 := by
    obtain ⟨n,e⟩ := mem_erase.mp hj
    have f : D x j i=18 := by rw [Dsymm];exact (mem_filter.mp e).2
    by_cases a : j ∈ F
    · have l : j≠i := by rintro rfl;rw [Dself] at f;omega
      exact ⟨j,mem_erase.mpr ⟨l,a⟩,.inl rfl⟩
    have m : ¬ ∀ k ∈ F, D x j k=18 → k=i := fun t => bad j (mem_compl.mpr a) n (lonePaid g hu p s z hi a f t)
    push Not at m;obtain ⟨k,hk,t,r⟩ := m
    exact ⟨k,mem_erase.mpr ⟨r,hk⟩,.inr t⟩
  have r := lineLimit g di (erase_subset y (shell x i 18)) h
  rw [card_erase_of_mem hi,b] at r
  have t := (shell_card x i 18).trans di
  by_cases n : y ∈ shell x i 18
  · rw [card_erase_of_mem n] at r;omega
  rw [erase_eq_of_notMem n] at r;omega

lemma uniformPayments (g : Good x) (di : deg x 18 i=5) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (c : C.card=8) (z : ∀ v, v≠a → vec x C v=0) (hi : i ∈ C) (y : I) :
    ∃ j ∈ Cᶜ, j≠y ∧ paysHit x C C i j := by
  by_contra! bad
  have h (j : I) (hj : j ∈ (bank x a u)ᶜ) : E x 18 i j ≤ if j=y then 1 else 0 := by
    unfold E;split
    · rename_i e;have v := mem_compl.mp hj
      rw [Dsymm] at e
      have n : j=y := by
        by_contra ne;exact bad j (mem_compl.mpr (fun l => v (p.sub l))) ne (midFourHit g hi (eightUniform g hu p c z v) e)
      rw [ite_eq_left n]
    split <;> decide
  have r := sum_le_sum h;rw [sum_ite_eq'] at r
  have := outerTips g (p.sub hi) di;split at r <;> omega

end A25.EvenCase
