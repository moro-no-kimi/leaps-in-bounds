import LeapsInBounds.Proofs.A25.RentPay4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

noncomputable def netCorner (x : Code 54) (a : J) (u : ℤ) (i : I) := cornerPay x a u i-2*cut22 x a u i
lemma netNN (g : Good x) (a : J) (u : ℤ) (i : I) : 0 ≤ netCorner x a u i := by
  unfold netCorner
  by_cases q : ∀ j ∉ bank x a u, D x j i≠22
  · rw [cutClear q,mul_zero,sub_zero];exact cornerNN g _ _ _
  push Not at q;obtain ⟨j,hj,e⟩ := q
  have f : D x i j=22 := by rw [Dsymm,e]
  have := (cornerCost g a u i).2.2;have := (farTired g (show 20≤D x i j by omega)).2
  rw [cutSplit g f hj];omega
lemma cutCorners (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (hj : j ∈ bank x a u)
    (e : 20 ≤ D x i j) : ∀ k ∈ F, cut22 x a u k=0 := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have j0 := clipKeep g hu p s m c z hi hj e
  have y : j ∈ F.erase i := mem_erase.mpr ⟨n.symm,j0⟩
  obtain ⟨k,l,kl,v⟩ := card_eq_two.mp (show ((F.erase i).erase j).card=2 by rw [card_erase_of_mem y,card_erase_of_mem hi,c])
  have t := cornersOpposite p s m z hi j0 n v kl
  have hk : k ∈ F := mem_of_mem_erase (mem_of_mem_erase (v.symm ▸ (show k ∈ ({k,l}:Finset I) by simp)))
  have hl : l ∈ F := mem_of_mem_erase (mem_of_mem_erase (v.symm ▸ (show l ∈ ({k,l}:Finset I) by simp)))
  intro b hb
  by_cases bi : b=i
  · subst b;exact cutPaid g e hj
  by_cases bj : b=j
  · subst b;exact cutPaid g (show 20 ≤ D x j i by rw [Dsymm];exact e) (p.sub (s hi))
  have w : b ∈ (F.erase i).erase j := mem_erase.mpr ⟨bj,mem_erase.mpr ⟨bi,hb⟩⟩
  rw [v,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl
  · exact cutPaid g (show 20 ≤ D x b l by omega) (p.sub (s hl))
  exact cutPaid g (show 20 ≤ D x b k by rw [Dsymm];omega) (p.sub (s hk))
lemma netHalf (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) :
    16 ≤ ∑ i ∈ C, netCorner x a u i := by
  have keep : (∑ i ∈ C, cut22 x a u i)=(∑ i ∈ F, cut22 x a u i) := by
    symm;apply sum_subset s;intro i hi h;apply cutClear;intro j hj e
    exact h (rentGap g hu p s z hi hj e).1
  unfold netCorner;rw [sum_sub_distrib,← mul_sum,keep]
  by_cases b : ∃ i ∈ F, 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
  · obtain ⟨i,hi,e,t⟩ := b
    rw [sum_eq_zero (cutCorners g hu p s m c z hi t e),mul_zero,sub_zero]
    exact cornerHalf g hu p s m c z
  push Not at b
  have r (i : I) (hi : i ∈ F) : 4*tired x i=surcharge x a u i := by
    unfold surcharge;rw [ite_eq_right (fun q => b i hi q.1 q.2)]
  have l := paySplit g hu p s z (fun _ hi di => twoPayments g di hu p s c z hi)
  have := offDouble g hu p s
  have t := sum_le_sum_of_subset_of_nonneg (f:=surcharge x a u) s fun i _ _ => (cornerCost g a u i).1
  rw [← sum_congr rfl r,← mul_sum] at t
  rw [c] at l;unfold cornerPay;rw [sum_add_distrib];omega

end A25.EvenCase
