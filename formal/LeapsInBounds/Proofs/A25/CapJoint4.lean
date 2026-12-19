import LeapsInBounds.Proofs.A25.CapTicket4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
def outTokens (x : Code 54) (a : J) (u : ℤ) (i : I) :=
    ∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j)
lemma outLimit (x : Code 54) (a : J) (u : ℤ) (i : I) : outTokens x a u i ≤ deg x 18 i+deg x 14 i := by
  unfold outTokens;rw [sum_add_distrib]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _)

lemma twoTickets (g : Good x) (a : J) (u : ℤ) (e : 20 ≤ D x i j) :
    outTokens x a u i+outTokens x a u j ≤ 6+score x i+score x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have h := isoInfo g e;have t := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e)
  have := lengths g i j n;have := noLast g i j
  have := outLimit x a u i;have := outLimit x a u j
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · have := (h.1 m).1;have := (t.1 (by rw [Dsymm,m])).1;have := fiveTips20 g m;omega
  have := h.2.1 m;have := t.2.1 (by rw [Dsymm,m]);omega

lemma closedSum (g : Good x) (keep : ∀ i ∈ C, mate x i ∈ C) (f : I → ℤ) :
    ∑ i ∈ C, (f i+f (mate x i))=2*∑ i ∈ C, f i := by
  have y (i : I) : mate x i ∈ C ↔ i ∈ C := ⟨fun h => invM g i ▸ keep _ h,keep i⟩
  have h := pairSum g (fun i => if i ∈ C then f i else 0)
  simp only [y,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at h
  rw [sum_add_distrib];exact h

lemma capClosed (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) (m : C.card=6) (i : I) (hi : i ∈ C) : mate x i ∈ C := by
  rcases matchCases x i with ⟨e,_⟩|e
  · rwa [e]
  by_contra h
  have q := single_le_sum (f:=gap x (mate x i)) (fun j _ => gapNN g _ j) hi
  have n : i≠mate x i := by intro y;rw [← y,Dself] at e;omega
  rw [capLine g hu p l m,ite_eq_right h,gapRev,gap,ite_eq_right n] at q;split at q <;> omega

lemma capPrice (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) (m : C.card=6) :
    72-2*((bank x a u).card:ℤ) ≤ ∑ i ∈ C, jointFee x i := by
  have h (i : I) (hi : i ∈ C) : outTokens x a u i+outTokens x a u (mate x i) ≤ 6+jointFee x i := by
    rcases matchCases x i with ⟨r,z⟩|e
    · have t : outTokens x a u i ≤ 3+deg x 14 i+deficit x i := (oneTicket g z (p.sub hi) (capInner g hu p l m hi)).1
      rw [r,jointFeeSolo z];have := defPos4 g i;omega
    rw [jointFee,← add_assoc];exact twoTickets g a u e
  have y := sum_le_sum h
  rw [closedSum g (capClosed g hu p l m),sum_add_distrib,sum_const,nsmul_eq_mul,m] at y
  have v : ((54-(bank x a u).card : ℕ):ℤ) ≤ ∑ i ∈ C, outTokens x a u i := capToken g hu p l m
  omega

end A25.EvenCase
