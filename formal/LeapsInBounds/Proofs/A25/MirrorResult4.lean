import LeapsInBounds.Proofs.A25.ShadeLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}



open LeapsInBounds.BinaryCode

/-- Necessary conditions only; no assumption on the input code. -/
theorem mirror53 (bad : ¬ UpperBound 25 12 53) : ∃ y : Code 54, Good y ∧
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
    (∀ a b u v, a ≠ b → (u=1 ∨ u= -1) → (v=1 ∨ v= -1) →
      (∀ i, leanRoot y i → windPin y a b u v i) →
      48*(54-(if S y ≤ 14 then 2*S y else S y)) ≤ 20*(54-u*s y a-v*s y b+u*v*t y a b)) ∧
    (S y ≤ 30 → ∀ a b f h E U V, ¬ BroadPatch y a b f h E U V) ∧
    (∀ a u, (u=1 ∨ u= -1) → lightBank y a u → (bank y a u).card ≤ 28) ∧
    (∀ a u, (u=1 ∨ u= -1) → ∀ n : ℕ, 24+n ≤ (bank y a u).card →
       ∃ F : Finset (Finset I), F.card=n ∧ (∀ C ∈ F, C ⊆ bank y a u ∧ atomBank y a C ∧ ∃ w, shard y a u C w) ∧
       ∀ C ∈ F, ∀ B ∈ F, C ≠ B → Disjoint C B) ∧
    (∃ a u C w, (u=1 ∨ u= -1) ∧ 28 ≤ (bank y a u).card ∧ (C : Finset I).card ≤ 7 ∧ atomBank y a C ∧ shard y a u C w) ∧
    (∃ i j, D y i j=20 ∨ D y i j=22) ∧ (∀ i j, D y i j ≠ 24) ∧
    N y 24=0 ∧ 4 ≤ N y 20+N y 22 ∧ 2*N y 20+5*N y 22 ≤ 270-N y 18 ∧
    (6 ≤ N y 20 ∨ 2 ≤ N y 22) ∧ (parityCount y=7 ∨ parityCount y=9 ∨ parityCount y=11 ∨ parityCount y=13) ∧
    Slack y=2*(270-N y 18)-5*N y 20-10*N y 22 ∧
    N y 20-Slack y ≤ circ y ∧ circ y ≤ N y 20 ∧ circ y%2=0 ∧ circ y ≤ 6 ∧
    (32*circ y+(∑ a, (s y a-linX y (crown y) a)^2) ≤ circ y^2+4*(parityCount y+N y 14)) ∧
    (∀ a u, (u=1 ∨ u= -1) → lightBank y a u → (bank y a u).card=28 →
      30+2*loadBank y a u ≤ N y 14+2*Slack y ∨
      104+2*loadBank y a u ≤ 2*N y 14+5*Slack y+5*(N y 20+N y 22)) ∧
    (∀ i j a u, 20 ≤ D y i j → (u=1 ∨ u= -1) → (bank y a u).card=28 → lightBank y a u → y i a≠y j a →
      24+2*(deg y 14 i+deg y 14 j) ≤ N y 14+(∑ v, residualD y v) ∨ 52 ≤ N y 14+2*Slack y+2*N y 20+2*N y 22) ∧
    238 ≤ N y 18 ∧ N y 18 ≤ 248 ∧ N y 18 % 2=0 ∧
    (∀ a u, (u=1 ∨ u= -1) → (bank y a u).card ≤ 28) ∧ (∀ a, s y a= -2 ∨ s y a=0 ∨ s y a=2) ∧
    (∀ i j, D y i j=20 → deg y 18 i+deg y 18 j ≤ 5) ∧
    (∀ i j, 20 ≤ D y i j → 2 ≤ score y i+score y j ∧ (D y i j=22 → 5 ≤ score y i+score y j)) ∧
    5*N y 20+10*N y 22 ≤ 2*(270-N y 18) ∧ 2*N y 20+5*N y 22 ≤ 2*S y ∧
    A y=4*parityCount y ∧ 5 ≤ parityCount y ∧ parityCount y ≤ 15 ∧ parityCount y%2=1 ∧
    2*S y+(parityCount y-11)^2 ≤ 64 ∧ 4*parityCount y ≤ 3*S y-(270-N y 18) ∧
    (parityCount y ≤ 9 → 20*parityCount y ≤ 10*S y-3*(270-N y 18)) ∧
    (parityCount y ≤ 11 → 160*parityCount y ≤ 90*S y-29*(270-N y 18)) ∧
    (∀ a, 32*ev y a ≤ ∑ i, pref y i a*tariff y i a) ∧
    (∑ i, tiltGain y i) ≤ (∑ i, tiltW y i)^2-52*(∑ i, tiltW y i)+25*A y ∧
    (2*N y 22+N y 20 ≤ funds y ∧ 2*funds y+N y 22 ≤ 2*S y ∧
    2*funds y+6*(270-N y 18) ≤ 2*S y+30*N y 20+29*N y 22 ∧
    raised y ≤ 30*funds y-48*N y 22-20*N y 20) ∧
    (∀ L R Z, TariffPlan (parityCount y) L R Z → ∀ r : ℤ,
      (896-4*r^2)*parityCount y+R*(270-N y 18)+funds y*(L-funds y) ≤
      (28*parityCount y+76+L)*S y+Z*N y 22+(10-2*r)*raised y) ∧
    (∀ a u C w, (u=1 ∨ u= -1) → shard y a u C w → lightBank y a u → C.card=8 →
      16 ≤ ∑ i ∈ C, shardPay y a u i) ∧
    (∀ i j a u, 20 ≤ D y i j → (u=1 ∨ u= -1) → (bank y a u).card=28 → lightBank y a u →
      ¬(i ∈ bank y a u ∧ j ∈ bank y a u) → (i ∈ bank y a u ∨ j ∈ bank y a u) →
      24 ≤ (∑ v ∈ bank y a u ∩ ({i,j} : Finset I)ᶜ, savedCut y ({i,j} : Finset I)ᶜ (bank y a u) v) ∨
      52 ≤ N y 14+4*(∑ v, tired y v)) ∧
    (∀ i j, 20 ≤ D y i j → gate (parityCount y) (N y 14) (260-N y 18+deg y 18 i+deg y 18 j)
      (∑ v, residualD y v) (∑ v ∈ ({i,j} : Finset I)ᶜ, blindMass y v) (blockPair y i j) (25-D y i j)) ∧
    (∀ a u, (u=1 ∨ u= -1) → lightBank y a u → (bank y a u).card=28 →
      30 ≤ N y 14+(∑ v, residualD y v) ∨ 52 ≤ N y 14+4*(∑ v ∈ bank y a u, tired y v)) ∧
    (∀ i j, 8*(∑ a, shareSite y i j a) ≤ 4*(25-D y i j)+(H y i+H y j)) ∧
    (∀ i j k l, Duo y i j k l →
      parityCount y ≤ spare y i j k l+5*blockPair y i j+5*blockPair y k l+3 ∨
      30 ≤ N y 14+(∑ v, residualD y v) ∨ 56 ≤ N y 14+4*(∑ v, tired y v)) ∧
    (∀ i j k z, deg y 18 i=5 → D y i j=18 → D y i z=18 → j≠z → k≠i → D y j k=18 → D y z k=18 → False) := by
  obtain ⟨y,g,u,z,t,a,v,b,h,_⟩ := switch53 bad
  refine ⟨y,g,u,z,t,a,v,b,h,fun _ _ e => positiveFar g e,fun _ _ e p => unitLimits g e p,
    (jointRate g).1,(jointRate g).2,straightRate g,wasteSix g,fun r => ⟨pay22 g r,cuspBound g r⟩,
    fun _ p => ⟨fanPairs g p,fun _ e => fanContact g p e⟩,
    fun _ _ e => fiveMarks g e,fun r => ⟨fivePay g r,newCusp g r⟩,fun s a => (ninePressure g s a).1,
    fun _ _ e d c q => ⟨shadowSign g e d c q,shadowBlock g e d c q⟩,
    blendPrice g,rootCount g,zeroSix g,fixedTen g,driftTotal g,noSmallPatch g,noFault g,noTwoSquares g,splitCost g,
    fun _ z => ⟨(leanRootMod g z).1,pulseSixteen g z⟩,
    fun _ _ _ _ ne hu hv => windLimit g ne hu hv,noBroadPatch g,
    fun _ _ hu => bank28 g hu,fun _ _ hu => shardPack g hu (Subset.refl _),?_,middleEdge g,noLast g,
    (middleTotals g).1,twoFarPairs g,(middleTotals g).2.2.1,extraFar g,active713 g,slackTotal g,
    (circFit g).1,(circFit g).2,circEven g,circCap g,circSquare g,fun _ _ hu l m => pinIncidence g hu l m,
    fun _ _ _ _ e hu m l z => splitCross g e hu m l z,rate238 g,cap248 g,countEven y 18 (by decide),
    fun a _ hu => allBanks g a hu,flatCol g,fun _ _ e => fiveTips20 g e,
    fun _ _ e => ⟨(farCharges g e).1,(farCharges g e).2.2⟩,(flatTotals g).1,(flatTotals g).2.1,
    flatGrid g,(activeRange g).1,(activeRange g).2.1,(activeRange g).2.2,budget32 g,(tariffPressure g).2.2 (activeRange g).2.1,
    (tariffPressure g).1,(tariffPressure g).2.1,tariffSite g,gainBound g,fundsBounds g,fun _ _ _ p r => rayPressure g p r,
    fun _ _ _ _ hu p l m => richEight g hu p l m,fun _ _ _ _ e hu m l h z => savedCross g e hu m l h z,
    fun _ _ e => openGate g e,fun _ _ hu l m => dearPrice g hu l m,shareBound g,
    fun _ _ _ _ h => by have := duoSmall g h;omega,fun _ _ _ _ di e t ne n v r => noLoneSquare g di e t ne n v r⟩
  obtain ⟨a,u,hu,m⟩ := largerBank g
  obtain ⟨T,sub,b⟩ := exists_subset_card_eq m
  obtain ⟨C,_,p,v,w,h⟩ := shardSmall g hu sub 4 (by omega) 7 (by omega)
  exact ⟨a,u,C,w,hu,m,v,p,h⟩


end A25.EvenCase
