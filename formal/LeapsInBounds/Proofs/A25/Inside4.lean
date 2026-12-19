import LeapsInBounds.Proofs.A25.SpokeBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma rim (hi : i ∈ bank x a u) (hj : j ∈ bank x a u) (hk : k ∈ bank x a u) :
    D x i j + D x i k + D x j k ≤ 48 := by
  have l (b : J) (_ : b ∈ univ) : (if a=b then (4:ℤ) else 0)-1 ≤
      X x i b*X x j b + X x i b*X x k b + X x j b*X x k b := by
    split
    · rename_i n;subst b;rw [onBank.mp hj,onBank.mp hk,← onBank.mp hi,← pow_two,Xsq];decide
    rcases Xpm x i b with e|e <;> rcases Xpm x j b with f|f <;> rcases Xpm x k b with h|h <;> rw [e,f,h] <;> decide
  have z := sum_le_sum l
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at z
  change _ ≤ dot x i j+dot x i k+dot x j k at z
  simp only [dot_dist] at z;norm_num at z;omega

lemma inShard (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C)
    (hj : j ∈ bank x a u) (e : 14 ≤ D x i j) : j ∈ C := by
  by_contra h
  have t := shardWall g hu p hj h hi
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  rw [gapRev,gap,ite_eq_right n] at t;omega

lemma insidePrice (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C)
    (t : ∀ j ∉ bank x a u, D x i j < 18) (e : 20 ≤ D x i j) : j ∈ C ∧ 5 ≤ jointFee x i := by
  have hj : j ∈ bank x a u := by by_contra n;have := t j n;omega
  have d : deg x 18 i=0 := by
    apply sum_eq_zero;intro k _;unfold E;split
    · rename_i h
      have hk : k ∈ bank x a u := by by_contra n;have := t k n;omega
      have n : j≠k := by rintro rfl;omega
      have := rim (p.sub hi) hj hk;have := g _ _ n;omega
    rfl
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have l := isoInfo g e;have r := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e)
  refine ⟨inShard g hu p hi hj (by omega),?_⟩;rw [jointFee,matchEq g e]
  have := lengths g i j n;have := noLast g i j
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with y|y
  · have := (l.1 y).1;have := (r.1 (by rw [Dsymm,y])).1
    have := deg_nn x 14 i;have := deg_nn x 14 j;have := (biasedFar g (show D x j i=20 by rw [Dsymm,y])).1;omega
  have := l.2.1 y;have := r.2.1 (by rw [Dsymm,y]);have := fiveMarks g y;omega

lemma blockCost (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C)
    (t : ∀ j ∉ bank x a u, D x i j < 18) : 5 ≤ jointFee x i := by
  rcases matchCases x i with ⟨_,z⟩|e
  · have := blindCap g (blindTip (p.sub hi) t);have := deg_nn x 14 i
    rw [jointFeeSolo z];unfold deficit;omega
  exact (insidePrice g hu p hi t e).2

end A25.EvenCase