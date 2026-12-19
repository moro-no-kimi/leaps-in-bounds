import LeapsInBounds.Proofs.A25.Partner4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma soloTip (g : Good x) (d : N x 18=270) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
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
  have reach (j : I) (hj : j ∈ shell x i 18 \ T) : ∃ k ∈ F.erase i, j=k ∨ D x j k=18 := by
    obtain ⟨e,t⟩ := mem_sdiff.mp hj
    have f : D x i j=18 := (mem_filter.mp e).2
    by_cases y : j ∈ bank x a u
    · have a : j ∈ F := by by_contra n;exact t (mem_filter.mpr ⟨e,y,n⟩)
      have h : j≠i := by rintro rfl;rw [Dself] at f;omega
      exact ⟨j,mem_erase.mpr ⟨h,a⟩,.inl rfl⟩
    obtain ⟨k,hk,l,n⟩ := bad j y f
    exact ⟨k,mem_erase.mpr ⟨n,hk⟩,.inr l⟩
  have m := nearLimit g d (sdiff_subset (t:=T) (s:=shell x i 18)) reach
  rw [card_erase_of_mem hi] at m
  have y : ((shell x i 18).card:ℤ)=5 := (shell_card x i 18).trans (regular54 g d i).1
  have t := card_sdiff_add_card_eq_card (show T ⊆ shell x i 18 from filter_subset _ _);omega

end A25.EvenCase