import LeapsInBounds.Proofs.A25.ThinBound4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma thinSet.three (g : Good x) (p : thinSet x a b F f W) (c : J) (hi : i ∈ F) (hj : j ∈ F)
    (ne : X x i c ≠ X x j c) (l : 2*f i<W) : 3 ≤ (F.filter (fun v => X x v c=X x i c)).card := by
  let T := F.filter fun v => X x v c=X x i c
  have m : i ∈ T := mem_filter.mpr ⟨hi,rfl⟩
  have q : (∑ v ∈ T, f v)=W := p.split c hi hj ne
  have y := single_le_sum (f:=fun v => W-2*f v) (s:=T) (fun v hv => sub_nonneg.mpr (p.halfLe g (mem_filter.mp hv).1)) m
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,q] at y
  suffices 3 ≤ T.card from this
  by_contra! h;have := mul_le_mul_of_nonneg_right (show (T.card:ℤ)≤2 by omega) p.wp.le;omega

theorem thinSet.halves (g : Good x) (p : thinSet x a b F f W) : F.card=4 ∧ ∀ i ∈ F, 2*f i=W := by
  have z (i : I) (hi : i ∈ F) : 2*f i=W := by
    have h := p.halfLe g hi
    by_contra low
    have other (j : I) (hj : j ∈ F.erase i) : 2*f j=W := by
      obtain ⟨n,m⟩ := mem_erase.mp hj
      have := p.halfLe g m
      by_contra bad
      have e : ∃ c, X x i c≠X x j c := by
        by_contra! q;have y := dotMax g n.symm;unfold dot at y
        simp only [q,← sq,Xsq,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at y;omega
      obtain ⟨c,e⟩ := e
      have l := p.three g c hi m e (by omega);have r := p.three g c m hi (Ne.symm e) (by omega)
      have v : Disjoint (F.filter fun v => X x v c=X x i c) (F.filter fun v => X x v c=X x j c) := by
        exact disjoint_left.mpr fun _ l r => e ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)
      have k := card_le_card (show (F.filter fun v => X x v c=X x i c) ∪ (F.filter fun v => X x v c=X x j c) ⊆ F from
        union_subset (filter_subset _ _) (filter_subset _ _));rw [card_union_of_disjoint v] at k;have := p.small;omega
    have s := sum_congr rfl other;rw [← mul_sum,sum_const,nsmul_eq_mul,card_erase_of_mem hi] at s
    have m := p.wt;rw [← add_sum_erase _ _ hi] at m
    have pos := (p.range i hi).1
    rcases le_or_gt F.card 4 with l|l
    · have := mul_le_mul_of_nonneg_right (show ((F.card-1:ℕ):ℤ) ≤3 by omega) p.wp.le;omega
    have := mul_le_mul_of_nonneg_right (show 4 ≤ ((F.card-1:ℕ):ℤ) by omega) p.wp.le;omega
  refine ⟨?_,z⟩
  have r := sum_congr rfl z;rw [← mul_sum,p.wt,sum_const,nsmul_eq_mul] at r
  have t := mul_right_cancel₀ (ne_of_gt p.wp) (show (F.card:ℤ)*W=4*W by omega);omega

end A25.EvenCase
