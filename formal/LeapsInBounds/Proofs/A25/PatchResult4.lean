import LeapsInBounds.Proofs.A25.PatchEnd4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

open LeapsInBounds.BinaryCode

/-- Necessary conditions only; no assumption on the input code. -/
theorem patch53 (bad : ¬ UpperBound 25 12 53) : ∃ y : Code 54, Good y ∧
    46 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
    0 ≤ S y ∧ S y ≤ 32 ∧ A y ≤ 132 ∧
    (1729+8*S y ≤ ∑ i, (H y i-2)*(H y i-18)) ∧
    (cyc (resid y) (resid y) (resid y) + 64*cyc (gap y) (gap y) (gap y) =
      186624-306*A y-180*B y+3*spreadSum y) ∧
    ((∀ i j, D y i j < 20) → 260 ≤ N y 18 ∧ N y 14+3*(270-N y 18) ≤ 32 ∧ noTri y) ∧
    (∀ i j, 20 ≤ D y i j → 1 ≤ score y i+score y j) ∧
    (∀ i j, 20 ≤ D y i j → score y i+score y j=1 →
      6 ≤ S y ∧ S y ≤ 14 ∧ 232 ≤ N y 18 ∧ 270-N y 18 ≤ 3*S y-2) ∧
    (7*(∑ i, burden y i)+20*(270-N y 18) ≤ 100*S y) ∧
    ((∑ i, burden y i)+32*(270-N y 18) ≤ 72*S y+2*A y+648) ∧
    (270-N y 18 ≤ 3*S y) ∧
    (28 ≤ S y → 270-N y 18=3*S y ∨ 270-N y 18+6 ≤ 3*S y) ∧
    (28 ≤ S y → N y 22 ≤ 3*S y-(270-N y 18) ∧
      2*cyc (gap y) (gap y) (gap y) ≤ 6*(A y+324+36*S y-16*(270-N y 18))+21*S y-38*(3*S y-(270-N y 18))+22*N y 22) ∧
    (∀ i, fan y i → 8 ≤ wingLinks y i ∧ (∀ j, D y i j=18 → contact y i j)) ∧
    (∀ i j, D y i j=22 → 5 ≤ deg y 14 i+deg y 14 j) ∧
    (28 ≤ S y → 5*N y 22 ≤ 2*(3*S y-(270-N y 18)) ∧
      2*cyc (gap y) (gap y) (gap y)+19*N y 22 ≤ 6*(A y+324+36*S y-16*(270-N y 18))+21*S y-38*(3*S y-(270-N y 18))) ∧
    (S y=30 → A y=36 → 636 ≤ cyc (gap y) (gap y) (gap y)) ∧
    (∀ i j, D y i j=18 → deg y 18 i=5 → deg y 16 i=3 → deg y 18 j=5 →
       (∀ a, shadow y i j a=1 ∨ shadow y i j a= -1) ∧
       ∃ v, D y i v=12 ∧ D y j v ≤ 14 ∧ (∀ k, D y i k=18 → D y k v ≤ 16) ∧ tollS y i j v ≤ 5) ∧
    (26 ≤ S y → 2*cyc (gap y) (gap y) (gap y) ≤ 6*(A y+324)+135*S y-66*(270-N y 18)) ∧
    22 ≤ (cleanRows y).card ∧ 6 ≤ (zeroSites y).card ∧ (fixedSites y).card ≤ 10 ∧
    (16*(parityCount y-10) ≤ ∑ a, ev y a*drift y a) ∧
    (∀ a b f h E U V, ¬ SmallPatch y a b f h E U V) ∧
    (∀ a b f h, ¬ OneFault y a b f h) ∧
    (∀ f h : J → ℤ, ¬ (∀ a b, liftR y a b=2*(f a*f b+h a*h b))) ∧
    (∀ f h, (∀ v, splitSite f h v) → (∀ v, s y v=2*h v) → 40 ≤ rCost y f h) ∧
    (∀ i, leanRoot y i → cusp y i % 4=0 ∧ (∀ a,
      (pulse y i a-8*deg y 16 i)%16=4*(1-X y i a*signStar y i a))) ∧
    ((196 ≤ N y 18 ∧ N y 18 ≤ 268 ∧ N y 18 % 2 = 0) ∨
     (N y 18 = 270 ∧ (∀ i j k, D y i j = 16 → D y i k = 16 → D y j k ≠ 16) ∧
       (∃ i, fan y i))) := by
  obtain ⟨y,g,u,z,t,a,v,b,h,w⟩ := switch53 bad
  refine ⟨y,g,u,z,t,a,v,b,h,fun _ _ e => positiveFar g e,fun _ _ e p => unitLimits g e p,
    (jointRate g).1,(jointRate g).2,straightRate g,wasteSix g,fun r => ⟨pay22 g r,cuspBound g r⟩,
    fun _ p => ⟨fanPairs g p,fun _ e => fanContact g p e⟩,
    fun _ _ e => fiveMarks g e,fun r => ⟨fivePay g r,newCusp g r⟩,fun s a => (ninePressure g s a).1,
    fun _ _ e d c q => ⟨shadowSign g e d c q,shadowBlock g e d c q⟩,
    blendPrice g,rootCount g,zeroSix g,fixedTen g,driftTotal g,noSmallPatch g,noFault g,noTwoSquares g,splitCost g,
    fun _ z => ⟨(leanRootMod g z).1,pulseSixteen g z⟩,?_⟩
  rcases w with ir|full
  · exact .inl ⟨rate196 g,ir.2.1,ir.2.2.1⟩
  exact .inr full




end A25.EvenCase