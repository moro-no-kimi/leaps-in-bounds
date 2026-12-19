import LeapsInBounds.Proofs.A25.CornerLink4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma mirrorMates (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (hj : j ∈ bank x a u)
    (e : 20 ≤ D x i j) : ∀ k ∈ F, ∃ v ∈ F, 20 ≤ D x k v := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have j0 := clipKeep g hu p s m c z hi hj e
  have y : j ∈ F.erase i := mem_erase.mpr ⟨n.symm,j0⟩
  obtain ⟨k,l,kl,v⟩ := card_eq_two.mp (show ((F.erase i).erase j).card=2 by rw [card_erase_of_mem y,card_erase_of_mem hi,c])
  have t := cornersOpposite p s m z hi j0 n v kl
  have hk : k ∈ F := mem_of_mem_erase (mem_of_mem_erase (v.symm ▸ (show k ∈ ({k,l}:Finset I) by simp)))
  have hl : l ∈ F := mem_of_mem_erase (mem_of_mem_erase (v.symm ▸ (show l ∈ ({k,l}:Finset I) by simp)))
  intro b hb
  by_cases bi : b=i
  · subst b;exact ⟨j,j0,e⟩
  by_cases bj : b=j
  · subst b;exact ⟨i,hi,by rw [Dsymm];exact e⟩
  have w : b ∈ (F.erase i).erase j := mem_erase.mpr ⟨bj,mem_erase.mpr ⟨bi,hb⟩⟩
  rw [v,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl
  · exact ⟨l,hl,by omega⟩
  exact ⟨k,hk,by rw [Dsymm];omega⟩
lemma mirrorMark (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (hj : j ∈ F)
    (y : ∃ v, v≠a ∧ vec x C v≠0) (e : 20 ≤ D x i j) : 1 ≤ ∑ k ∈ Fᶜ, E x 14 k i := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have r := single_le_sum (f:=gap x i) (fun v _ => gapNN g i v) hj
  rw [gap,ite_eq_right n] at r
  have t := cornerLess g p s m c z hi y
  have h := halfLine g hu p s z (.inl hi)
  rw [← sum_sdiff s,sum_congr rfl (fun v hv => show rateF F v*gap x i v=2*gap x i v by rw [rateF,ite_eq_right (mem_sdiff.mp hv).2]),
    sum_congr rfl (fun v hv => show rateF F v*gap x i v=gap x i v by rw [rateF,ite_eq_left hv,one_mul]),← mul_sum] at h
  change 2*(∑ k ∈ C \ F, gap x i k)+(∑ k ∈ F, gap x i k)=6 at h
  have v : ∃ k ∈ C \ F, gap x i k≠0 := by by_contra! f;rw [sum_eq_zero f] at h;omega
  obtain ⟨k,hk,l⟩ := v
  have v := (mem_sdiff.mp hk).2
  have q := single_le_sum (f:=gap x i) (fun v _ => gapNN g i v) hk
  have nn := gapNN g i k;have ne : i≠k := by rintro rfl;exact v hi
  have a := single_le_sum (f:=fun j => E x 14 j i) (fun j _ => eNonneg x 14 j i) (mem_compl.mpr v : k ∈ Fᶜ)
  have : gap x i k=1 := by omega
  rw [gap,ite_eq_right ne] at this;have := lengths g i k ne
  rwa [Esymm,E,ite_eq_left (show D x i k=14 by omega)] at a

end A25.EvenCase