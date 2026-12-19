import LeapsInBounds.Proofs.A25.BlendCone4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma isolatedGap (g : Good x) (e : D x i j=20) (b : deg x 14 i=0) (v : I) (nv : v≠j) :
    gap x i v=0 ∨ (gap x i v=2 ∧ D x i v=16) ∨ (gap x i v=3 ∧ D x i v=18) := by
  by_cases n : i=v
  · simp [gap,n]
  have t : D x i v ≠ 14 := by intro h;have r := degHere x i v;rw [h,b] at r;omega
  have := g j v (Ne.symm nv);have := perimeter x i j v;have := lengths g i v n
  rw [gap,ite_eq_right n];omega
lemma outerBlend (g : Good x) (e : D x i j=20) (b : deg x 14 i+deg x 14 j=0) (v : I)
    (ni : v≠i) (nj : v≠j) : gap x i v+gap x j v ≤ 2*blend x i j v ∧ gap x i v*gap x j v=0 := by
  have := deg_nn x 14 i;have := deg_nn x 14 j
  have y := isolatedGap g e (by omega) v nj
  have z := isolatedGap g (i:=j) (j:=i) (by rw [Dsymm,e]) (by omega) v ni
  have := perimeter x i j v
  simp only [blend,inBoth];constructor
  · split_ifs <;> omega
  rw [mul_eq_zero];omega

theorem eightBlend (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4)
    (c : deg x 16 i+deg x 16 j=8) (b : deg x 14 i+deg x 14 j=0) : cusp x i+cusp x j ≤ 8 := by
  let f := blend x i j
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have cost (v w : I) : gap x i v*gap x v w*gap x i w+gap x j v*gap x v w*gap x j w ≤ 4*(f v*gap x v w*f w) := by
    have low (v : I) : 0 ≤ f v := by unfold f blend;split_ifs <;> decide
    have nn := mul_nonneg (show 0 ≤ (4:ℤ) by decide) (mul_nonneg (mul_nonneg (low v) (gapNN g v w)) (low w))
    by_cases h : v=i ∨ v=j ∨ w=i ∨ w=j
    · have h0 (a : I) : gap x i a*gap x j a=0 := by
        by_cases q : a=i ∨ a=j
        · rcases q with rfl|rfl <;> simp [gap]
        exact (outerBlend g e b a (by tauto) (by tauto)).2
      have z (a : I) : gap x a a=0 := by simp [gap]
      have eq : gap x i v*gap x v w*gap x i w+gap x j v*gap x v w*gap x j w=0 := by
        rcases h with rfl|rfl|rfl|rfl
        · rcases mul_eq_zero.mp (h0 w) with k|k <;> simp [z,k]
        · rcases mul_eq_zero.mp (h0 w) with k|k <;> simp [z,k]
        · rw [gapRev x v w];rcases mul_eq_zero.mp (h0 v) with k|k <;> simp [z,k]
        rw [gapRev x v w];rcases mul_eq_zero.mp (h0 v) with k|k <;> simp [z,k]
      rw [eq];exact nn
    have l := (outerBlend g e b v (by tauto) (by tauto)).1
    have r := (outerBlend g e b w (by tauto) (by tauto)).1
    have h1 := mul_le_mul l r (add_nonneg (gapNN g i w) (gapNN g j w)) (by change 0 ≤ 2*f v;have := low v;omega)
    have h2 : gap x i v*gap x i w+gap x j v*gap x j w ≤ 4*(f v*f w) := by
      unfold f;nlinarith only [h1,mul_nonneg (gapNN g i v) (gapNN g j w),mul_nonneg (gapNN g j v) (gapNN g i w)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (gapNN g v w)]
  have y := sum_le_sum (s:=univ) fun v _ => sum_le_sum (s:=univ) fun w _ => cost v w
  simp only [sum_add_distrib,← mul_sum] at y
  have t := blendCone g e d c;unfold cusp cone;unfold cone at t;unfold f at y;omega

end A25.EvenCase