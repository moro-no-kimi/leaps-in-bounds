import LeapsInBounds.Proofs.A25.RentExit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma paySplit (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (s : F ⊆ C)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j))
    (h : ∀ i ∈ F, deg x 18 i=5 → ∀ y : I, ∃ j ∈ Fᶜ, j≠y ∧ paysHit x F F i j) :
    2*(F.card:ℤ)+(∑ i ∈ F, cut22 x a u i) ≤ (∑ j ∈ Fᶜ, ∑ i ∈ F, E x 14 j i)+2*(∑ i ∈ F, tired x i) := by
  classical
  let P (i j : I) : ℤ := if paysHit x F F i j then 1 else 0
  have nn (i j : I) : 0 ≤ P i j := by unfold P;split <;> decide
  have low (i : I) (hi : i ∈ F) : 2 ≤ (∑ j ∈ Fᶜ, P i j)+2*tired x i := by
    have t := sum_nonneg (s:=Fᶜ) fun j _ => nn i j
    unfold tired;split
    · rename_i d
      obtain ⟨j,hj,_,e⟩ := h i hi d i
      obtain ⟨k,hk,n,l⟩ := h i hi d j
      have z := sum_le_sum_of_subset_of_nonneg (f:=P i)
        (show ({k,j} : Finset I) ⊆ Fᶜ by simp [insert_subset_iff,hk,hj]) (fun v _ _ => nn i v)
      rw [sum_pair n,show P i k=1 from ite_eq_left l,show P i j=1 from ite_eq_left e] at z;omega
    omega
  have high (j : I) (_ : j ∈ Fᶜ) : (∑ i ∈ F, P i j)+(∑ i ∈ F, rent22 x a u j i) ≤ ∑ i ∈ F, E x 14 j i := by
    by_cases r : ∃ i ∈ F, j ∉ bank x a u ∧ D x j i=22
    · obtain ⟨i,hi,hj,e⟩ := r
      have t := (rentGap g hu p s z (s hi) hj e).2
      have no (k : I) (hk : k ∈ F) : P k j=0 := by
        apply ite_eq_right;intro b
        have n : i≠k := by rintro rfl;have := b.1;omega
        have := g _ _ n;have := perimeter x j i k;have := b.1;omega
      have v : (∑ k ∈ F, rent22 x a u j k) ≤ deg x 22 j := by
        simp only [rent22,ite_eq_right hj];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
      rw [sum_eq_zero no];have := slack22 g e;omega
    push Not at r
    have clear (k : I) (hk : k ∈ F) : rent22 x a u j k=0 := by unfold rent22;split;exact rfl;exact ite_eq_right (r k hk (by assumption))
    rw [sum_eq_zero clear,add_zero]
    by_cases y : ∃ i ∈ F, paysHit x F F i j
    · obtain ⟨i,hi,t⟩ := y
      obtain ⟨k,hk,e⟩ := t.2.2
      have r := single_le_sum (f:=E x 14 j) (fun v _ => eNonneg x 14 j v) hk
      rw [sum_eq_single_of_mem i hi,show P i j=1 from ite_eq_left t]
      · rwa [show E x 14 j k=1 from ite_eq_left e] at r
      intro v hv n;exact ite_eq_right (fun u => n (t.2.1 v hv u.1))
    push Not at y
    rw [sum_eq_zero (fun v hv => show P v j=0 from ite_eq_right (y v hv))]
    exact sum_nonneg fun v _ => eNonneg x 14 j v
  have q := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_comm] at q
  have v := sum_le_sum high;rw [sum_add_distrib,sum_comm (f:=fun j i => rent22 x a u j i)] at v
  have y (i : I) : (∑ j ∈ Fᶜ, rent22 x a u j i)=cut22 x a u i := by
    apply sum_subset (subset_univ _);intro j _ b;exact ite_eq_left (p.sub (s (notMem_compl.mp b)))
  simp only [y] at v;linarith only [q,v]

end A25.EvenCase
