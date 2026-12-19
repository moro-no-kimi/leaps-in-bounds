import LeapsInBounds.Proofs.A25.Edges4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def wedge (x : Code 54) (i : I) := ∑ j ∈ shell x i 14, ∑ k ∈ shell x i 14, gap x j k
def link (x : Code 54) (i : I) := ∑ k ∈ shell x i 16, ∑ j ∈ shell x i 14, E x 16 k j

lemma linkSum (x : Code 54) : cyc (E x 14) (E x 16) (E x 16) = ∑ i, link x i := by
  unfold cyc link; apply sum_congr rfl; intro i _; rw [sum_comm]
  simp only [shell,sum_filter]; apply sum_congr rfl; intro k _
  rw [ite_sum_zero]
  apply sum_congr rfl; intro j _; rw [Esymm x 16 k i,Esymm x 16 j k]; unfold E; split_ifs <;> decide
lemma wedgeSum (x : Code 54) : cyc (E x 14) (gap x) (E x 14) = ∑ i, wedge x i := by
  unfold cyc wedge; apply sum_congr rfl; intro i _
  simp only [shell,sum_filter]; apply sum_congr rfl; intro j _
  rw [ite_sum_zero]; apply sum_congr rfl; intro k _; rw [Esymm x 14 k i]
  unfold E; split_ifs <;> simp
lemma linkCap (x : Code 54) (c : ∀ i, deg x 16 i ≤ 2) (i : I) : link x i ≤ deg x 16 i ∧ (deg x 14 i = 0 → link x i = 0) := by
  constructor
  · have z (k : I) (hk : k ∈ shell x i 16) : ∑ j ∈ shell x i 14, E x 16 k j ≤ 1 := by
      have h : i ∉ shell x i 14 := by simp [shell,Dself]
      have t := sum_le_sum_of_subset_of_nonneg (f:=E x 16 k) (subset_univ (insert i (shell x i 14)))
        (fun u _ _ => eNonneg x 16 k u)
      rw [sum_insert h,Esymm x 16 k i,show E x 16 i k = 1 by simp [E,(mem_filter.mp hk).2]] at t
      have u := t.trans (c k)
      exact (show ∀ v : ℤ, 1+v ≤ 2 → v ≤ 1 from by intro v; omega) _ u
    simpa [link,shell_card] using sum_le_sum z
  intro d; have e : shell x i 14 = ∅ := card_eq_zero.mp (by have := shell_card x i 14; omega)
  simp [link,e]

theorem incidenceUpper (g : Good x) (d : N x 18 = 270) :
    cyc (gap x) (gap x) (gap x) ≤ ∑ i, (12*link x i+3*wedge x i) := by
  have z := cubeAdd (heavy x) (E x 14) 1; dsimp only at z
  rw [← gapHeavy g d,heavyZero g d,heavyTwo g d,linkSum] at z
  have h := cycAdd (heavy x) (E x 14) (E x 14) (E x 14) 1
  rw [← gapHeavy g d,rotate (gap x),rotate (E x 14) (E x 14) (gap x),wedgeSum,rotate (heavy x),
    rotate (E x 14) (E x 14) (heavy x)] at h
  have a : 0 ≤ cyc (E x 14) (E x 14) (E x 14) := by
    unfold cyc; repeat' (apply sum_nonneg; intro _ _)
    exact mul_nonneg (mul_nonneg (eNonneg _ _ _ _) (eNonneg _ _ _ _)) (eNonneg _ _ _ _)
  rw [rotate (E x 14) (E x 14) (heavy x)] at z
  rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith only [z,h,a]

end A25.EvenCase