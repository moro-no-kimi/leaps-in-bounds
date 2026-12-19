import LeapsInBounds.Proofs.A25.Slack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def peak (x : Code 54) (m : ℤ) (i : I) : ℤ := if deg x 14 i = m then 1 else 0
def peaks (x : Code 54) (m : ℤ) := ∑ i, peak x m i
lemma peakBound (x : Code 54) (m : ℤ) : m*(m-1)*peaks x m ≤ bSquare x-N x 14 ∧ ∀ i,
    deg x 14 i ^ 2-deg x 14 i-m*(m-1)*peak x m i ≤ bSquare x-N x 14-m*(m-1)*peaks x m := by
  have l (i : I) (_ : i ∈ univ) : 0 ≤ deg x 14 i ^ 2-deg x 14 i-m*(m-1)*peak x m i := by
    unfold peak; split
    · rename_i h; rw [h]; nlinarith
    have := deg_nn x 14 i; rcases (show deg x 14 i=0 ∨ 1 ≤ deg x 14 i by omega) with e|e <;> nlinarith
  have y := sum_nonneg l
  have z (i : I) := single_le_sum l (mem_univ i)
  simp only [sum_sub_distrib,← mul_sum] at y z
  exact ⟨sub_nonneg.mp y,z⟩
lemma peakSlack (x : Code 54) (m r : ℤ) (u : ∀ i, deg x 14 i = m ∨ deg x 14 i ≤ m-r) (h : 0 ≤ r) :
    r^2*(N x 14-2*m*peaks x m) ≤ slack x m := by
  have l (i j : I) : r^2*(E x 14 i j - E x 14 i j*(peak x m i+peak x m j)) ≤
      E x 14 i j*((m-deg x 14 i)*(m-deg x 14 j)) := by
    unfold E; split
    · unfold peak; split_ifs
      · rename_i e f; rw [e,f]; nlinarith only [sq_nonneg r]
      · rename_i e _; rw [e]; simp
      · rename_i _ e; rw [e]; simp
      rename_i a b
      have y := (u i).resolve_left a; have z := (u j).resolve_left b
      nlinarith only [mul_le_mul (show r ≤ m-deg x 14 i by omega) (show r ≤ m-deg x 14 j by omega) h (by omega : 0 ≤ m-deg x 14 i)]
    simp
  have y := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => l i j))
  simp only [← mul_sum,sum_sub_distrib,sumEnds] at y
  have t (i : I) : deg x 14 i*peak x m i = m*peak x m i := by unfold peak; split <;> simp [*]
  simp_rw [t,← mul_sum] at y
  unfold slack N deg peaks; unfold deg at y; nlinarith only [y]
lemma peak20 (x : Code 54) (n : N x 14 = 20) (u : ∀ i, deg x 14 i ≤ 6)
    (b : bSquare x ≤ 74) : 8 ≤ slack x 6 := by
  have h := (peakBound x 6).1
  have l := peakSlack x 6 1 (fun i => by have := u i; omega) (by decide); omega
lemma peak22 (x : Code 54) (n : N x 14 = 22) (u : ∀ i, deg x 14 i ≤ 5)
    (b : bSquare x ≤ 70) : 8 ≤ slack x 5 := by
  obtain ⟨h,t⟩ := peakBound x 5
  by_cases f : peaks x 5 ≤ 1
  · have l := peakSlack x 5 1 (fun i => by have := u i; omega) (by decide); omega
  have v (i : I) : deg x 14 i = 5 ∨ deg x 14 i ≤ 5-2 := by
    by_contra! bad
    have y : deg x 14 i = 4 := by have := u i; omega
    have z := t i; rw [y,show peak x 5 i = 0 by simp [peak,y]] at z; omega
  have := peakSlack x 5 2 v (by decide); omega

end A25.EvenCase
