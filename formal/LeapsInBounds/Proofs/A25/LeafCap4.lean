import LeapsInBounds.Proofs.A25.LeafBank4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma leafBound (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) (hi : i ∈ C) :
    6*w i ≤ (∑ j, w j)+((∑ j, w j)-1)*leaf x i := by
  let W := ∑ j, w j
  have v (i j : I) : gap x i j ≤ (3-(if i=j then 3 else 0)) ∧ gap x i j ≤ (if i=j then 0 else 2)+E x 18 i j := by
    rcases shortLengths g short i j with h|h|h|h|h
    · subst j;norm_num [gap,E,Dself]
    all_goals unfold gap E;split_ifs <;> omega
  have r (k : I) : 3*w k ≤ W := by
    by_cases e : k ∈ C
    · have b := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (v k j).1 (p.nn j))
      rw [shardInner g hu p (p.sub e)] at b
      simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← sum_mul] at b
      unfold W;omega
    rw [p.off e, mul_zero];exact p.mass.le
  unfold leaf;split
  · rename_i d
    have b (j : I) (_ : j ∈ univ) : 3*(w j*gap x i j) ≤ 6*w j-(if i=j then 6*w j else 0)+W*E x 18 i j := by
      have y := mul_le_mul_of_nonneg_right (r j) (eNonneg x 18 i j)
      have a := mul_le_mul_of_nonneg_left (v i j).2 (p.nn j)
      by_cases n : i=j <;> simp only [n,↓reduceIte] at a y ⊢ <;> nlinarith only [a,y]
    have y := sum_le_sum b
    rw [← mul_sum,shardInner g hu p (p.sub hi),sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ _),← mul_sum] at y
    have t := mul_le_mul_of_nonneg_left d p.mass.le
    unfold W at y;unfold deg at t;have := p.mass;linarith only [y,t,this]
  rename_i d;rw [mul_zero,add_zero]

  obtain ⟨j,e,z⟩ := l i (p.sub hi) (by omega)
  have l := single_le_sum (f:=fun v => w v*gap x j v) (fun v _ => mul_nonneg (p.nn _) (gapNN g j v)) (mem_univ i)
  have b := shardOuter g hu p e
  have r : 3 ≤ gap x j i := by
    have n : j≠i := by intro y;subst j;rw [Dself] at z;omega
    rw [gapRev];unfold gap;rw [ite_eq_right n.symm];omega
  have := mul_le_mul_of_nonneg_left r (p.nn i);omega

end A25.EvenCase