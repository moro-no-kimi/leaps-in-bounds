import LeapsInBounds.Proofs.A25.Degrees4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem exclude106 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) (nc : N x 16=106)
    (n : N x 14=20 ∨ N x 14=22 ∨ N x 14=24) : False := by
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  rw [nc] at ea
  obtain ⟨t,p,_⟩ := mixNonneg x c
  have y := mixSpread g d
  have z := highSpread g (by omega)
  rcases n with n|n|n
  · have a : A x=44 := by omega
    have u := slackLower x 6 (by decide) c (mixCap g d 6 a)
    have w := slackProjection g d 6
    rw [n] at w; rw [a] at z
    have v := peak20 x n (flatCap g d c 6 (by decide) a (by omega)) (by omega); omega
  · have a : A x=36 := by omega
    have u := slackLower x 5 (by decide) c (mixCap g d 5 a)
    have w := slackProjection g d 5
    rw [n] at w; rw [a] at z
    have v := peak22 x n (flatCap g d c 5 (by decide) a (by omega)) (by omega); omega
  have a : A x=28 := by omega
  have u := slackLower x 4 (by decide) c (mixCap g d 4 a)
  have w := slackProjection g d 4; have v := price28 g d c a
  rw [n] at w; rw [a] at z; omega

def fivePairs (x : Code 54) : Prop :=
  (N x 14=28 ∧ N x 16=102) ∨ (N x 14=30 ∧ N x 16=102) ∨ (N x 14=22 ∧ N x 16=104) ∨
  (N x 14=24 ∧ N x 16=104) ∨ (N x 14=26 ∧ N x 16=104)
lemma onlyFive (g : Good x) (d : N x 18 = 270) (s : sparse x) : fivePairs x := by
  obtain ⟨c,_,⟨p,q⟩,l,u,e,f,h,i,j,k⟩ := s
  have b : N x 14 ≠ 32 := noThirtyTwo g d c
  have a : N x 14 = 30 → N x 16 ≠ 100 := noThirty g d c
  have y := excludeLowPairs g d c
  have z : N x 16 ≠ 106 := fun v => exclude106 g d c v (by have := (h v).1; omega)
  have t : N x 16 = 102 ∨ N x 16 = 104 := by omega
  rcases t with t|t
  · have w : N x 14=28 ∨ N x 14=30 := by
      have r := j t; unfold lowPair at y; rw [t] at y; norm_num at y; omega
    exact w.elim (fun r => .inl ⟨r,t⟩) (fun r => .inr (.inl ⟨r,t⟩))
  have w : N x 14=22 ∨ N x 14=24 ∨ N x 14=26 := by
    have r := i t; have : N x 14 ≠ 20 := fun r => y (.inr (.inr (.inr (.inr ⟨r,t⟩))))
    omega
  refine .inr (.inr ?_)
  rcases w with r|r|r
  · exact .inl ⟨r,t⟩
  · exact .inr (.inl ⟨r,t⟩)
  exact .inr (.inr ⟨r,t⟩)

open LeapsInBounds.BinaryCode
/-- Necessary conditions only. The separate upper54 theorem excludes the larger size. -/
theorem cubic53 (bad : ¬ UpperBound 25 12 53) : ∃ y : Code 54, Good y ∧
    46 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
    0 ≤ S y ∧ S y ≤ 32 ∧ A y ≤ 132 ∧
    (1729+8*S y ≤ ∑ i, (H y i-2)*(H y i-18)) ∧
    (cyc (resid y) (resid y) (resid y) + 64*cyc (gap y) (gap y) (gap y) =
      186624-306*A y-180*B y+3*spreadSum y) ∧
    ((∀ i j, D y i j < 20) → 260 ≤ N y 18 ∧ N y 14+3*(270-N y 18) ≤ 32 ∧ noTri y) ∧
    ((174 ≤ N y 18 ∧ N y 18 ≤ 268 ∧ N y 18 % 2 = 0 ∧
       (270-N y 18 ≤ 3*S y ∨ (S y ≤ 20 ∧ 198 ≤ N y 18))) ∨
     (N y 18 = 270 ∧ (∀ i j k, D y i j = 16 → D y i k = 16 → D y j k ≠ 16) ∧
       ((∃ i, fan y i) ∨ (sparse y ∧ fivePairs y ∧ cyc (gap y) (gap y) (gap y) ≤ 24*N y 14)))) := by
  obtain ⟨y,g,u,z,t,a,v,h,w⟩ := combined53 bad
  refine ⟨y,g,u,z,t,a,v,cubicIdentity g,fun l => ⟨(h l).1,(h l).2,shortNoTri g l⟩,?_⟩
  rcases w with ir|⟨d,m⟩
  · exact .inl ir
  refine .inr ⟨d,regularNoTri g d,?_⟩
  rcases m with full|s
  · exact .inl full
  have b := onlyFive g d s; have e := (regularTotals g d).2.1
  exact .inr ⟨s,b,weightedTriangles g d s.1 (by unfold fivePairs at b; omega)⟩

end A25.EvenCase