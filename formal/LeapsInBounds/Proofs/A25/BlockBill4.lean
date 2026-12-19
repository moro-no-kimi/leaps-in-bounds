import LeapsInBounds.Proofs.A25.Inside4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma fourLine (g : Good x) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (m : C.card=4) (j : I) :
    ∑ i ∈ C, gap x j i=if j ∈ C then 6 else if j ∈ bank x a u then 0 else 2 := by
  have y := (shardFour g hu p).2 m
  have e := rowVec x j C
  have v : vec x C a=4*u := by
    unfold vec;rw [sum_congr rfl (fun i hi => onBank.mp (p.sub hi)),sum_const,nsmul_eq_mul,m];norm_num
  rw [sum_eq_single a,v] at e
  · simp only [gapLine g,diagU,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,sum_const,nsmul_eq_mul,m] at e
    by_cases hj : j ∈ C
    · rw [onBank.mp (p.sub hj),ite_eq_left hj] at e;rw [ite_eq_left hj]
      rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
    rw [ite_eq_right hj] at e ⊢;split
    · rename_i t;rw [onBank.mp t] at e;rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
    rename_i t;have d : X x j a= -u := by have := Xpm x j a;rw [onBank] at t;omega
    rw [d] at e;rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
  · intro b _ hb;rw [y b hb,mul_zero]
  simp
lemma fourCost (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=4) :
    20 ≤ ∑ i ∈ C, jointFee x i := by
  have t (i : I) (hi : i ∈ C) : 5 ≤ jointFee x i := by
    apply blockCost g hu p hi
    intro j hj
    have n : j≠i := by rintro rfl;exact hj (p.sub hi)
    have r := single_le_sum (f:=gap x j) (fun k _ => gapNN g j k) hi
    rw [fourLine g hu p m,ite_eq_right (show j∉C from fun z => hj (p.sub z)),ite_eq_right hj,gap,ite_eq_right n] at r
    rw [Dsymm];omega
  have r := sum_le_sum t;rw [sum_const,nsmul_eq_mul,m] at r;exact r

lemma heavyCost (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (b : (bank x a u).card ≤ 32) (hi : i ∈ C) (h : ∑ j, w j < 6*w i) :
    10 ≤ ∑ j ∈ C, jointFee x j := by
  have t (j : I) (e : j ∉ bank x a u) : D x i j < 18 := by
    by_contra! z
    have l := single_le_sum (f:=fun v => w v*gap x j v) (fun v _ => mul_nonneg (p.nn _) (gapNN g j v)) (mem_univ i)
    have q := shardOuter g hu p e
    have r : 3 ≤ gap x j i := by
      have n : j≠i := by intro y;subst j;rw [Dself] at z;omega
      rw [gapRev];unfold gap;rw [ite_eq_right n.symm];omega
    have := mul_le_mul_of_nonneg_left r (p.nn i);omega
  have cut (T : Finset I) (hs : T ⊆ C) : ∑ j ∈ T, jointFee x j ≤ ∑ j ∈ C, jointFee x j :=
    sum_le_sum_of_subset_of_nonneg hs fun i _ _ => jointFree g i
  rcases matchCases x i with ⟨_,z⟩|e
  · have y := blindTip (p.sub hi) t
    by_cases d : deg x 18 i=4
    · have sub : shell x i 18 ⊆ C := by
        intro j hj;have m := (mem_filter.mp hj).2
        apply inShard g hu p hi _ (by omega);by_contra n;have := t j n;omega
      have l : Spoke x a u i (shell x i 18) := ⟨by simp [shell,Dself],by have := shell_card x i 18;omega,
        p.sub hi,sub.trans p.sub,blindNorm g d y⟩
      exact le_trans (by decide : (10:ℤ) ≤ 18) ((spokeCost g hu l b).trans (cut _ (insert_subset hi sub)))
    have := blindCap g y;have := deg_nn x 14 i
    apply le_trans _ (single_le_sum (f:=jointFee x) (fun j _ => jointFree g j) hi)
    rw [jointFeeSolo z];unfold deficit;omega
  have y := insidePrice g hu p hi t e
  have n : i ≠ mate x i := by intro q;rw [← q,Dself] at e;omega
  have l := cut {i,mate x i} (insert_subset hi (singleton_subset_iff.mpr y.1))
  rw [sum_pair n,jointFee,jointFee,invM g] at l;unfold jointFee at y;omega

end A25.EvenCase
