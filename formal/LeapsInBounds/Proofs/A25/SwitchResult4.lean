import LeapsInBounds.Proofs.A25.NoSparse4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

open LeapsInBounds.BinaryCode

/-- Necessary conditions only; no assumption on the input code. -/
theorem switch53 (bad : ¬ UpperBound 25 12 53) : ∃ y : Code 54, Good y ∧
    46 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
    0 ≤ S y ∧ S y ≤ 32 ∧ A y ≤ 132 ∧
    (1729+8*S y ≤ ∑ i, (H y i-2)*(H y i-18)) ∧
    (cyc (resid y) (resid y) (resid y) + 64*cyc (gap y) (gap y) (gap y) =
      186624-306*A y-180*B y+3*spreadSum y) ∧
    ((∀ i j, D y i j < 20) → 260 ≤ N y 18 ∧ N y 14+3*(270-N y 18) ≤ 32 ∧ noTri y) ∧
    ((174 ≤ N y 18 ∧ N y 18 ≤ 268 ∧ N y 18 % 2 = 0 ∧
       (270-N y 18 ≤ 3*S y ∨ (S y ≤ 20 ∧ 198 ≤ N y 18))) ∨
     (N y 18 = 270 ∧ (∀ i j k, D y i j = 16 → D y i k = 16 → D y j k ≠ 16) ∧
       (∃ i, fan y i))) := by
  obtain ⟨y,g,u,z,t,a,v,h,w⟩ := combined53 bad
  refine ⟨y,g,u,z,t,a,v,cubicIdentity g,fun l => ⟨(h l).1,(h l).2,shortNoTri g l⟩,?_⟩
  rcases w with ir|⟨d,m⟩
  · exact .inl ir
  refine .inr ⟨d,regularNoTri g d,?_⟩
  rcases m with full|s
  · exact full
  exact (noSparse g d s).elim

end A25.EvenCase
