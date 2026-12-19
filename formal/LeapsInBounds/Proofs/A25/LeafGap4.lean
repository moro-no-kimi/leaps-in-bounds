import LeapsInBounds.Proofs.A25.LeafSplit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma cappedTotal (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) :
    (C.card:ℤ)+30 ≤ ∑ i ∈ C, ∑ j ∈ C, gap x i j := by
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
  have b (i : I) (hi : i ∈ C) : W-6*w i ≤ W*n i-6*(w i*n i) := by
    have t : 6*w i ≤ W := l i hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h i hi)) (sub_nonneg.mpr t)]
  have t := sum_le_sum b
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,shardSum p,y] at t
  apply le_of_mul_le_mul_left _ p.mass
  change W*((C.card:ℤ)+30) ≤ W*(∑ i ∈ C, n i)
  change (C.card:ℤ)*W-6*W ≤ W*(∑ i ∈ C, n i)-6*(6*W) at t
  linarith only [t]

theorem cappedGap (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) :
    C.card=6 ∨ 8 ≤ C.card := by
  have t := sum_le_sum l
  rw [← mul_sum,shardSum p,sum_const,nsmul_eq_mul] at t
  have small : 6 ≤ C.card := by exact_mod_cast (le_of_mul_le_mul_right t p.mass)
  by_contra! bad;have m : C.card=7 := by omega
  have y (b : J) (_ : b ∈ univ) : 1+(if a=b then (48:ℤ) else 0) ≤ vec x C b*vec x C b := by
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
  have := cappedTotal g hu p l;omega


lemma leafSeven (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) (m : C.card=7) : 1 ≤ leaves x C := by
  by_contra! n
  have t (i : I) (hi : i ∈ C) : 6*w i ≤ ∑ j, w j := by
    have k := leafBound g short hu p l hi
    have v := single_le_sum (s:=C) (f:=leaf x) (fun i _ => leafNN x i) hi
    unfold leaves at n;have := leafNN x i;rw [show leaf x i=0 by omega,mul_zero,add_zero] at k;exact k
  have := cappedGap g hu p t;omega

end A25.EvenCase
