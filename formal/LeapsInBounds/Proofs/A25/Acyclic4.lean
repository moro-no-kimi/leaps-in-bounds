import LeapsInBounds.Proofs.A25.Crossing4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v : Fin m} {a : J}

/-- Cost of a 16-triangle with all three centers saturated, allowing deficient tips. -/
theorem triangleCost (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (r : deg x 18 k = 5)
    (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16) :
    48 ≤ N x 14 + 4*(5*(m:ℤ)-N x 18) := by
  obtain ⟨a,b,c,t⟩ := brightToll g p q r e f h
  let S := tips x i j k; let T := bright x i j k a
  have row (v : Fin m) (hv : v ∈ T) : (∑ u ∈ S, E x 18 u v) ≤ if v ∈ Sᶜ then ∑ u ∈ S, E x 14 u v else 0 := by
    by_cases e' : v ∈ S
    · rw [ite_eq_right (by simp [e'])]; apply sum_nonpos; intro u hu
      simp [E,tipInner g p q r e f h hu e']
    rw [ite_eq_left (mem_compl.mpr e')]; exact t v hv e'
  have y := sum_le_sum row; rw [← sum_filter] at y
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun v => ∑ u ∈ S, E x 14 u v)
    (show T.filter (fun v => v ∈ Sᶜ) ⊆ Sᶜ from fun _ v => (mem_filter.mp v).2) (fun v _ _ => epos x S v 14)
  have w := y.trans z; have l := crossingLower g p q r e f h b c
  have s := crossingBudget x S; unfold T S at *; omega

def noTri (x : Code m) : Prop := ∀ i j k, deg x 18 i = 5 → deg x 18 j = 5 → deg x 18 k = 5 →
    D x i j = 16 → D x i k = 16 → D x j k ≠ 16

theorem shortNoTri {y : Code 54} (g : Good y) (s : ∀ i j, D y i j < 20) : noTri y := by
  intro i j k p q r e f h
  have t := triangleCost g p q r e f h; have := shortOnly g s; omega

theorem regularNoTri {y : Code 54} (g : Good y) (d : N y 18 = 270) (i j k : I)
    (e : D y i j = 16) (f : D y i k = 16) : D y j k ≠ 16 := by
  intro h
  have t := triangleCost g (regular54 g d i).1 (regular54 g d j).1 (regular54 g d k).1 e f h
  have := (regularTotals g d).1; have := (scoreFloor g).1; omega

end A25.EvenCase
