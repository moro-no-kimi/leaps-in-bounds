import LeapsInBounds.Proofs.A25.TinySplit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma quarterTotal (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 4*w i ≤ ∑ j, w j) :
    (C.card:ℤ)+20 ≤ ∑ i ∈ C, ∑ j ∈ C, gap x i j := by
  let W := ∑ j, w j
  let n (i : I) := ∑ j ∈ C, gap x i j
  have h (i : I) (hi : i ∈ C) : 1 ≤ n i := by
    by_contra! b
    have m (j : I) (hj : j ∈ C) : w j*gap x i j=0 := by
      have t := single_le_sum (f:=gap x i) (fun k _ => gapNN g i k) hj
      unfold n at b;have := gapNN g i j;rw [show gap x i j=0 by omega,mul_zero]
    have e := shardInnerC g hu p (p.sub hi);rw [sum_eq_zero m] at e;have := p.pos hi;omega
  have y : (∑ i ∈ C, w i*n i)=6*W := by
    simp only [n,mul_sum]; rw [sum_comm]
    have r (i : I) (hi : i ∈ C) : (∑ j ∈ C, w j * gap x j i) = 6*w i := by
      rw [← shardInnerC g hu p (p.sub hi)];apply sum_congr rfl;intro j _;rw [gapRev]
    rw [sum_congr rfl r,← mul_sum,shardSum p]
  have b (i : I) (hi : i ∈ C) : W-4*w i ≤ W*n i-4*(w i*n i) := by
    have t : 4*w i ≤ W := l i hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h i hi)) (sub_nonneg.mpr t)]
  have t := sum_le_sum b
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,shardSum p,y] at t
  apply le_of_mul_le_mul_left _ p.mass
  change W*((C.card:ℤ)+20) ≤ W*(∑ i ∈ C, n i)
  change (C.card:ℤ)*W-4*W ≤ W*(∑ i ∈ C, n i)-4*(6*W) at t
  linarith only [t]

lemma fiveLarge (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=5) :
    ∃ i ∈ C, (∑ j, w j) < 4*w i := by
  by_contra! l
  have y (b : J) (_ : b ∈ univ) : 1+(if a=b then (24:ℤ) else 0) ≤ vec x C b*vec x C b := by
    split
    · rename_i h;subst b
      have s : vec x C a=(C.card:ℤ)*u := by
        unfold vec;rw [sum_congr rfl (fun j hj => onBank.mp (p.sub hj)),sum_const,nsmul_eq_mul]
      rw [s,m];rcases hu with rfl|rfl <;> decide
    have z := vecParity x C b;rw [m] at z
    have e := sq_ge_one_of_odd (z:=vec x C b) z;rw [sq] at e;omega
  have t := sum_le_sum y
  rw [crossVec] at t
  have q (i : I) (hi : i ∈ C) : (∑ j ∈ C, dot x i j)=(C.card:ℤ)+24-4*(∑ j ∈ C, gap x i j) := by
    simp only [gapLine g,diagU,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left hi,sum_const,nsmul_eq_mul];ring
  rw [sum_congr rfl q] at t
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,m] at t
  have := quarterTotal g hu p l;omega



lemma shardPair (g : Good x) (p : shard x a u C w) (hi : i ∈ C) (hj : j ∈ C) (n : i≠j) :
    2*(w i+w j) ≤ ∑ k, w k := by
  have e : ∃ b, b≠a ∧ X x i b=X x j b := by
    by_contra! h
    have r (b : J) (_ : b ∈ univ) : X x i b*X x j b ≤ (if a=b then (2:ℤ) else 0)-1 := by
      by_cases t : a=b
      · rw [ite_eq_left t];rcases Xpm x i b with y|y <;> rw [y] <;> have := Xpm x j b <;> omega
      have := h b (Ne.symm t);rw [ite_eq_right t]
      rcases Xpm x i b with y|y <;> rw [y] <;> have := Xpm x j b <;> omega
    have q := sum_le_sum r
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at q
    change dot x i j ≤ _ at q;rw [dot_dist] at q;have := lengths g i j n;have := noLast g i j;omega
  obtain ⟨b,t,y⟩ := e
  have v : ({i,j} : Finset I) ⊆ C.filter (fun v => X x v b=X x i b) := by simp [insert_subset_iff,singleton_subset_iff,hi,hj,y]
  have q := sum_le_sum_of_subset_of_nonneg (f:=w) v (fun k _ _ => p.nn k)
  rw [sum_pair n] at q;linarith only [q,shardHalf p t _ (Xpm x i b)]

end A25.EvenCase