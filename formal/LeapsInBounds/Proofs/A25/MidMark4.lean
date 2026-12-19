import LeapsInBounds.Proofs.A25.MidFour4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midFourK (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4) : parityCount x=11 := by
  obtain ⟨a,u,hu,b⟩ := largerBank g
  have := (midFourInside g n e d hu (le_antisymm (allBanks g a hu) b)).2.1
  have h := (midStart g n).2.2.1;have t := budget32 g
  by_contra y
  have := sq_pos_of_ne_zero (show parityCount x-11≠0 by omega);omega
lemma midAllHigh (g : Good x) (k : parityCount x=11) (i : I)
    (h : ∀ a, ev x a=1 → pref x i a=1) : H x i=22 := by
  have y : seats x i=parityCount x := by
    apply sum_congr rfl;intro a _;rcases classVal x a with t|t
    · have := (prefEq g i a).2;unfold pref at *;split <;> omega
    exact (h a t).trans t.symm
  have := seatsEq g i;omega
lemma midOutHit (x : Code 54) (a : J) (u : ℤ) (hi : i ∉ bank x a u)
    (q : (∑ z ∈ bank x a u, offCost x a u z)=N x 14) (e : D x i k=14) : k ∈ bank x a u := by
  have h (j : I) (_ : j ∈ (bank x a u)ᶜ) : (∑ v ∈ bank x a u, E x 14 j v) ≤ deg x 14 j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
  have t := single_le_sum (f:=fun j => deg x 14 j - (∑ v ∈ bank x a u, E x 14 j v))
    (fun j hj => sub_nonneg.mpr (h j hj)) (mem_compl.mpr hi)
  have l := sum_add_sum_compl (bank x a u) (deg x 14)
  have b : (∑ j ∈ (bank x a u)ᶜ, ∑ v ∈ bank x a u, E x 14 j v)=∑ v ∈ bank x a u, exit14 x a u v := by
    rw [sum_comm];exact sum_congr rfl fun v _ => sum_congr rfl fun j _ => Esymm _ _ _ _
  rw [sum_sub_distrib,b] at t;unfold offCost N at q;rw [sum_add_distrib] at q
  by_contra nk
  have w := single_le_sum (f:=E x 14 i) (fun v _ => eNonneg _ _ _ _) (mem_compl.mpr nk)
  rw [show E x 14 i k=1 by simp [E,e]] at w
  have y : (∑ v ∈ bank x a u, E x 14 i v)+(∑ v ∈ (bank x a u)ᶜ, E x 14 i v)=deg x 14 i := sum_add_sum_compl _ _
  linarith! only [w,y,l,q,t]
lemma midUnmarked (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4) : deg x 14 i=0 := by
  apply sum_eq_zero;intro v _;unfold E;split
  · rename_i y
    have b := degHere x i v;rw [y] at b
    have h : H x v=22 := by
      apply midAllHigh g (midFourK g n e d);intro a t
      obtain ⟨u,hu,m,p⟩ := midActive g a t
      obtain ⟨c,z,l⟩ := midFourInside g n e d hu m
      exact (p v).mp (midOutHit x a u (by intro w;have := l w;omega) (c.trans z.symm) y)
    have ne : v ∈ ({i,j} : Finset I)ᶜ := by
      have vi : v≠i := by rintro rfl;rw [Dself] at y;omega
      have vj : v≠j := by rintro rfl;omega
      simp [vi,vj]
    have z := single_le_sum (f:=deficit x) (fun r _ => defPos4 g r) ne
    rw [(midTotal g n e).2.1] at z;unfold deficit at z
    have f := rowH g v;norm_num at f;have := deg_nn x 14 v;have := deg_nn x 16 v
    have := deg_nn x 20 v;have := deg_nn x 22 v;have := deg_nn x 24 v;omega
  rfl

end A25.EvenCase
