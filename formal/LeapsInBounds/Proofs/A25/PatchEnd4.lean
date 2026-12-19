import LeapsInBounds.Proofs.A25.PatchBudget4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma patchImpossible (c v e : ℤ) (l : 0 ≤ c) (r : c ≤ 3) (m : (2*v-8*c)%16=8)
    (w : |e| ≤ 24) (y : -22+48*c=2*(9-4*c)^2+2*v^2+8+e) : False := by
  obtain ⟨u,hu⟩ : (4:ℤ) ∣ v := by omega
  have t : (32:ℤ) ∣ 2*v^2 := ⟨u^2,by rw [hu];ring⟩
  have b := abs_le.mp w
  have n := sq_nonneg v
  rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num at y <;> try omega
  · apply squareGap v 5 (by decide) <;> norm_num <;> omega
  apply squareGap v 6 (by decide) <;> norm_num <;> omega

theorem noSmallPatch (g : Good x) (a b : J) (f h : J → ℤ) (E : J → J → ℤ) (U V : Finset J) :
    ¬ SmallPatch x a b f h E U V := by
  intro p
  obtain ⟨i,z⟩ := leanRootExists g
  exact patchImpossible _ _ _ (deg_nn x 16 i) (leanRootFacts g z).2.1 (patchBulk g z p)
    (patchCharge g z p) (patchSquare g z p)

end A25.EvenCase
