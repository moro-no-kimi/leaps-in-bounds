import LeapsInBounds.Proofs.A25.NoRegular4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

/-- Count deficient exterior tips; a repeated partner consumes at least two. -/
def lapse (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  ∑ j ∈ (bank x a u)ᶜ, (if deg x 18 j=5 then (0:ℤ) else E x 18 i j)
lemma lapseNN (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ lapse x a u i := by
  apply sum_nonneg;intro j _;split
  · exact le_refl _
  exact eNonneg _ _ _ _
lemma weakTip (g : Good x) (di : deg x 18 i=5) (l : lapse x a u i<2)
    {j y : I} (e : D x i j=18) (t : D x i y=18) (n : k≠i)
    (v : j=k ∨ j ∉ bank x a u ∧ D x j k=18) (r : y=k ∨ y ∉ bank x a u ∧ D x y k=18) : j=y := by
  by_contra ne
  have h := starClean g i di j y e t ne
  rcases v with rfl|⟨hj,v⟩ <;> rcases r with rfl|⟨hy,r⟩
  · exact ne rfl
  · rw [Dsymm] at r;omega
  · omega
  have dj : deg x 18 j≠5 := fun q => ne (nearUnique g di q e t n (.inr v) (.inr r))
  have dy : deg x 18 y≠5 := fun q => ne (nearUnique g di q t e n (.inr r) (.inr v)).symm
  have sub : ({j,y} : Finset I) ⊆ (bank x a u)ᶜ := by
    simp only [insert_subset_iff,singleton_subset_iff];exact ⟨mem_compl.mpr hj,mem_compl.mpr hy⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun v => if deg x 18 v=5 then (0:ℤ) else E x 18 i v) sub
    (fun v _ _ => by split;exact le_refl _;exact eNonneg _ _ _ _)
  rw [sum_pair ne,ite_eq_right dj,ite_eq_right dy] at b
  unfold lapse at l
  rw [show E x 18 i j=1 by simp [E,e],show E x 18 i y=1 by simp [E,t]] at b
  exact not_le.mpr l b

lemma weakLimit (g : Good x) (di : deg x 18 i=5) (l : lapse x a u i<2) {T : Finset I} (s : T ⊆ shell x i 18)
    (h : ∀ j ∈ T, ∃ k ∈ F.erase i, j=k ∨ j ∉ bank x a u ∧ D x j k=18) : T.card≤(F.erase i).card := by
  classical
  choose! k f q using h
  have e (j : I) (hj : j ∈ T) : D x i j=18 := (mem_filter.mp (s hj)).2
  apply card_le_card_of_injOn k f
  intro j hj y hy a
  have t := q y hy
  rw [← a] at t
  exact weakTip g di l (e j hj) (e y hy)
    (ne_of_mem_erase (f j hj)) (q j hj) t


lemma weakSolo (g : Good x) (di : deg x 18 i=5) (l : lapse x a u i<2) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (b : F.card=4) (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) :
    ∃ j ∉ bank x a u, D x i j=18 ∧ ∀ k ∈ F, D x j k=18 → k=i := by
  classical
  let T := (shell x i 18).filter fun j => j ∈ bank x a u ∧ j ∉ F
  have sm : T.card ≤ 1 := by
    have v (j : I) (hj : j ∈ T) : j ∈ C ∧ rateF F j*gap x i j=6 := by
      obtain ⟨e,hj,n⟩ := mem_filter.mp hj
      have f := gapAt18 (show D x i j=18 from (mem_filter.mp e).2)
      refine ⟨?_,by rw [rateF,ite_eq_right n,f];decide⟩
      by_contra l;rw [gapRev,shardWall g hu p hj l (s hi)] at f;omega
    apply card_le_one.mpr;intro j hj k hk;by_contra n
    have sub : ({j,k} : Finset I) ⊆ C := by
      intro y hy;rcases mem_insert.mp hy with rfl|h
      · exact (v _ hj).1
      rw [mem_singleton.mp h];exact (v k hk).1
    have r := sum_le_sum_of_subset_of_nonneg (f:=fun y => rateF F y*gap x i y) sub
      (fun y _ _ => mul_nonneg (by unfold rateF;split <;> decide) (gapNN g i y))
    rw [sum_pair n,(v j hj).2,(v k hk).2,halfLine g hu p s z (.inl hi)] at r;omega
  by_contra! bad
  have reach (j : I) (hj : j ∈ shell x i 18 \ T) : ∃ k ∈ F.erase i, j=k ∨ j ∉ bank x a u ∧ D x j k=18 := by
    obtain ⟨e,t⟩ := mem_sdiff.mp hj
    have f : D x i j=18 := (mem_filter.mp e).2
    by_cases y : j ∈ bank x a u
    · have a : j ∈ F := by by_contra n;exact t (mem_filter.mpr ⟨e,y,n⟩)
      have h : j≠i := by rintro rfl;rw [Dself] at f;omega
      exact ⟨j,mem_erase.mpr ⟨h,a⟩,.inl rfl⟩
    obtain ⟨k,hk,l,n⟩ := bad j y f
    exact ⟨k,mem_erase.mpr ⟨n,hk⟩,.inr ⟨y,l⟩⟩
  have m := weakLimit g di l (sdiff_subset (t:=T) (s:=shell x i 18)) reach
  rw [card_erase_of_mem hi] at m
  have y : ((shell x i 18).card:ℤ)=5 := (shell_card x i 18).trans di
  have t := card_sdiff_add_card_eq_card (show T ⊆ shell x i 18 from filter_subset _ _);omega


end A25.EvenCase