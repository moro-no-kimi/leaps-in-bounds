import LeapsInBounds.Proofs.A25.Cube4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def gap (x : Code 54) (i j : I) := if i=j then (0:ℤ) else (D x i j-12)/2
lemma gapLine (g : Good x) (i j : I) : dot x i j = 1+24*diagU i j-4*gap x i j := by
  rw [dot_dist]; unfold diagU gap; split
  · subst j; rw [Dself]; decide
  rename_i n; have := g i j n; omega
lemma gapRev (x : Code 54) (i j : I) : gap x i j = gap x j i := by unfold gap; rw [Dsymm]; simp only [eq_comm (a:=i)]
lemma gapNN (g : Good x) (i j : I) : 0 ≤ gap x i j := by unfold gap; split; decide; rename_i n; have := g i j n; omega
lemma cycScale (x : Code 54) :
    let W := fun i j => -4*gap x i j
    cyc W W W = -64*cyc (gap x) (gap x) (gap x) := by
  simp only [cyc,mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _; ring
lemma centeredSq (x : Code 54) : (∑ i, ∑ j, (dot x i j + -1*unitMat i j)^2) = energy x-2*A x+2916 := by
  have z (i j : I) : (dot x i j + -1*unitMat i j)^2 = dot x i j^2-2*dot x i j+1 := by unfold unitMat; ring
  simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum,sumDot,massH,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← energy_rows]; ring

/-- Exact third-moment compatibility of all column correlations and all weighted distance triangles. -/
theorem cubicIdentity (g : Good x) :
    cyc (resid x) (resid x) (resid x) + 64*cyc (gap x) (gap x) (gap x) =
    186624-306*A x-180*B x+3*spreadSum x := by
  let U := fun i j => dot x i j + -1*unitMat i j
  have a := cubeAdd (dot x) unitMat (-1)
  have b := cubeShift U (fun i j => by unfold U unitMat; rw [dotRev]) (-24)
  have c := cubeShift (t x) (tRev x) (-54)
  have z : (fun i j => U i j+ -24*diagU i j) = (fun i j => -4*gap x i j) := by
    funext i j; unfold U unitMat; rw [gapLine g]; ring
  have y : (fun i j => t x i j+ -54*diagU i j) = resid x := by
    funext i j; unfold diagU resid; split <;> norm_num; ring
  have u : (∑ i, U i i) = 1296 := by simp [U,unitMat,dot_dist,Dself]
  have o : cyc unitMat unitMat unitMat = 54^3 := by simp [cyc,unitMat]
  have t0 : (∑ a, t x a a) = 1350 := by simp [tdiag]
  have v : (∑ i, ∑ j, U i j ^ 2) = energy x - 2*A x + 2916 := centeredSq x
  dsimp only at a b c
  rw [massCube,massTwice,o,gramCube] at a
  rw [z,v,u,Fintype.card_fin] at b; rw [y,t0,Fintype.card_fin] at c
  have d := cycScale x; dsimp only at d; rw [d] at b
  change cyc U U U = _ at a; rw [a] at b
  have s := energy_eq g; norm_num at s; unfold energy at *; push_cast at *; linarith only [s,b,c]

end A25.EvenCase