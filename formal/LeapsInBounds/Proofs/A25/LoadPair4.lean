import LeapsInBounds.Proofs.A25.Biased4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma biasedFar (g : Good x) (e : D x i j=20) :
    deg x 18 i ≤ 3 ∧ (1 ≤ deg x 18 i → deg x 16 i ≤ 10) ∧ (2 ≤ deg x 18 i → deg x 16 i ≤ 6) ∧
    (3 ≤ deg x 18 i → deg x 16 i ≤ 3) := by
  have := deg_nn x 16 i
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! bad
    have y := biasedSOS g i j 4 0 2 1 1 (by decide) (by decide) (.inr e) (by omega) (by omega) (by decide);norm_num at y
  · intro h;by_contra! bad
    have y := biasedSOS g i j 1 11 5 3 2 (by decide) (by decide) (.inr e) (by omega) (by omega) (by decide);norm_num at y
  · intro h;by_contra! bad
    have y := biasedSOS g i j 2 7 5 3 2 (by decide) (by decide) (.inr e) (by omega) (by omega) (by decide);norm_num at y
  intro h;by_contra! bad
  have y := biasedSOS g i j 3 4 6 3 2 (by decide) (by decide) (.inr e) (by omega) (by omega) (by decide);norm_num at y
lemma fourSolo (g : Good x) (v : I) (d : 4 ≤ deg x 18 v) : deg x 16 v ≤ 7 := by
  by_contra! bad
  have y := biasedSOS g v v 4 8 5 0 2 (by decide) (by decide) (.inl rfl) (by omega) (by omega) (by decide);norm_num at y
def burden (x : Code 54) (i : I) := if deg x 18 i=0 then max 0 (-6-H x i) else 2*max 0 (-6-H x i)
lemma normCapS (g : Good x) : 3*(A x+4*parityCount x)+8*S x ≤ 556 := by
  have h := scoreEq g; norm_num at h
  have l := (parityGrid g).2.2; unfold missing at l
  nlinarith only [l,h,sq_nonneg (parityCount x-14)]
lemma hFloor (g : Good x) (v : I) : -46 ≤ H x v ∧ (6 ≤ S x → -42 ≤ H x v) := by
  have := normCapS g; have := classLower x v; have := (noNegativeTotal g).1; have t := rowH g v;omega
lemma soloToll (g : Good x) (v : I) (u : ∀ w, D x v w<20) : 3*burden x v ≤ 40*score x v := by
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r v=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := u j;split <;> omega
  have t := rowH g v;rw [z 20 (by decide),z 22 (by decide),z 24 (by decide)] at t
  rw [solo x u];unfold deficit burden;have := cap18 g v;have := deg_nn x 14 v;have := cap16 g (i:=v)
  have := fourSolo g v;have := (hFloor g v).1;split <;> omega

end A25.EvenCase