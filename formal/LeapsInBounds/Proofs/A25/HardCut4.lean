import LeapsInBounds.Proofs.A25.NextLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma farErase (e : 20 ≤ D x i j) :
    (∑ z ∈ ({i,j} : Finset I)ᶜ, ∑ v ∈ ({i,j} : Finset I)ᶜ, E x 14 z v)+2*(deg x 14 i+deg x 14 j)=N x 14 := by
  let U : Finset I := {i,j}
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have s : (∑ z ∈ U, deg x 14 z)=deg x 14 i+deg x 14 j := by unfold U;rw [sum_pair ne]
  have zero : (∑ z ∈ U, ∑ v ∈ U, E x 14 z v)=0 := by
    unfold U;rw [sum_pair ne,sum_pair ne,sum_pair ne];simp [E,Dself,show D x i j≠14 by omega,show D x j i≠14 by rw [Dsymm];omega]
  have w (V : Finset I) : (∑ z ∈ V, ∑ v ∈ U, E x 14 z v)+(∑ z ∈ V, ∑ v ∈ Uᶜ, E x 14 z v)=∑ z ∈ V, deg x 14 z := by
    rw [← sum_add_distrib];exact sum_congr rfl fun z _ => sum_add_sum_compl _ _
  have y : (∑ z ∈ Uᶜ, ∑ v ∈ U, E x 14 z v)=∑ v ∈ U, ∑ z ∈ Uᶜ, E x 14 v z := by
    rw [sum_comm];exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => Esymm _ _ _ _
  have t : (∑ z ∈ U, deg x 14 z)+(∑ z ∈ Uᶜ, deg x 14 z)=N x 14 := sum_add_sum_compl _ _
  have := w U;have := w Uᶜ;unfold U at *;omega
lemma cutPack (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (P Q : I → ℤ) (pn : ∀ i, 0 ≤ P i) (qn : ∀ i, 0 ≤ Q i)
    (six : ∀ C, groupSix x a u C → 8 ≤ ∑ i ∈ C, P i)
    (cost : ∀ C w, shard x a u C w → C.card ≤ 8 → 16 ≤ (C.card:ℤ)+(∑ i ∈ C, Q i)) :
    24 ≤ (∑ i ∈ bank x a u, P i) ∨ 36 ≤ ∑ i ∈ bank x a u, Q i := by
  by_cases big : 24 ≤ (∑ i ∈ bank x a u, P i)
  · exact .inl big
  right
  obtain ⟨F,b,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have h : ∑ C ∈ F, C.card ≤ 28 := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne),← m]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have f := sum_le_sum_of_subset_of_nonneg (f:=P) incl fun i _ _ => pn i
  have y := sum_le_sum_of_subset_of_nonneg (f:=Q) incl fun i _ _ => qn i
  rw [sum_biUnion dis] at f y
  have quota (C : Finset I) (hc : C ∈ F) : (if C.card=6 then (8:ℤ) else 0) ≤ ∑ i ∈ C, P i := by
    split
    · exact six C ⟨by assumption,(q C hc).2.2⟩
    exact sum_nonneg fun i _ => pn i
  have cut := (sum_le_sum quota).trans f;rw [← sum_filter,sum_const,nsmul_eq_mul] at cut
  have total : ∑ C ∈ F, (C.card:ℤ) ≤28 := by exact_mod_cast h
  have top (C : Finset I) (hc : C ∈ F) : 8 ≤ (C.card:ℤ)+(if C.card=6 then (2:ℤ) else 0) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;have := shardGap g hu z l;split <;> omega
  have v (C : Finset I) (hc : C ∈ F) : C.card≤8 := by
    have t := single_le_sum (f:=fun A : Finset I => (A.card:ℤ)+(if A.card=6 then (2:ℤ) else 0)-8)
      (fun A ha => sub_nonneg.mpr (top A ha)) hc
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b] at t
    split at t <;> omega
  have k (C : Finset I) (hc : C ∈ F) : 16 ≤ (C.card:ℤ)+(∑ i ∈ C, Q i) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;exact cost C w z (v C hc)
  simp only [id_eq] at y
  have t := sum_le_sum k;rw [sum_add_distrib,sum_const,nsmul_eq_mul,b] at t;omega


end A25.EvenCase
