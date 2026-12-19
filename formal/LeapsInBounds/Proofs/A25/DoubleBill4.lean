import LeapsInBounds.Proofs.A25.TwoPayments4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma payDouble (x : Code 54) (F : Finset I)
    (h : ∀ i ∈ F, deg x 18 i=5 → ∀ y : I, ∃ j ∈ Fᶜ, j≠y ∧ paysHit x F F i j) :
    2*(F.card:ℤ) ≤ (∑ j ∈ Fᶜ, ∑ i ∈ F, E x 14 j i)+2*(∑ i ∈ F, tired x i) := by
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
  have high (j : I) (_ : j ∈ Fᶜ) : (∑ i ∈ F, P i j) ≤ ∑ i ∈ F, E x 14 j i := by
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
  linarith only [q,sum_le_sum high]

lemma offDouble (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (s : F ⊆ C) :
    2*(∑ j ∈ Fᶜ, ∑ i ∈ F, E x 14 j i) ≤ ∑ i ∈ C, offCost x a u i := by
  let B := bank x a u
  have cut (j : I) (hj : j ∈ B \ C) : (∑ i ∈ F, E x 14 j i)=0 := by
    obtain ⟨v,r⟩ := mem_sdiff.mp hj
    apply sum_eq_zero;intro i hi
    have h := shardWall g hu p v r (s hi)
    have n : j≠i := by rintro rfl;exact r (s hi)
    rw [gap,ite_eq_right n] at h;unfold E;split <;> omega
  have br (U : Finset I) (t : C ⊆ U) :
      (∑ j ∈ Fᶜ, ∑ i ∈ F, E x 14 j i) = (∑ j ∈ C \ F, ∑ i ∈ F, E x 14 j i)+
        (∑ j ∈ U \ C, ∑ i ∈ F, E x 14 j i)+(∑ j ∈ Uᶜ, ∑ i ∈ F, E x 14 j i) := by
    rw [← sum_union,← sum_union]
    · congr 1;ext j;simp only [mem_compl,mem_union,mem_sdiff];have := @s j;have := @t j;tauto
    · exact disjoint_left.mpr fun j hj r => mem_compl.mp r ((mem_union.mp hj).elim
        (fun y => t (mem_sdiff.mp y).1) (fun y => (mem_sdiff.mp y).1))
    exact disjoint_left.mpr fun j hj r => (mem_sdiff.mp r).2 (mem_sdiff.mp hj).1
  have e := br B p.sub;rw [sum_eq_zero cut,add_zero] at e
  have v : (∑ j ∈ C \ F, ∑ i ∈ F, E x 14 j i) ≤ ∑ j ∈ C \ F, deg x 14 j :=
    sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ F) fun i _ _ => eNonneg _ _ _ _
  have z : (∑ j ∈ Bᶜ, ∑ i ∈ F, E x 14 j i) ≤ ∑ i ∈ C, exit14 x a u i := by
    rw [sum_comm];apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun i _ _ => (exitPos x a u i).1))
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => (Esymm _ _ _ _).le
  have q : (∑ j ∈ Fᶜ, ∑ i ∈ F, E x 14 j i) ≤ ∑ i ∈ F, deg x 14 i := by
    rw [sum_comm];apply sum_le_sum;intro i _
    rw [sum_congr rfl (fun j _ => Esymm x 14 j i)];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => eNonneg _ _ _ _)
  unfold offCost;rw [sum_add_distrib,← sum_sdiff s (f:=deg x 14)]
  linarith only [e,v,z,q]

end A25.EvenCase
