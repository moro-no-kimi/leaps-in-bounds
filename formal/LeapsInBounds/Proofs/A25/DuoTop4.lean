import LeapsInBounds.Proofs.A25.DuoFilter4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


lemma duoTop (g : Good x) (n : 256 ≤ N x 18) (h : Duo x i j k l) :
    N x 18=256 ∧ parityCount x=9 ∧ N x 14=20 ∧ (∑ v, residualD x v)=0 ∧
    deg x 18 i+deg x 18 j=3 ∧ deg x 18 k+deg x 18 l=3 ∧ spare x i j k l ≤ 0 := by
  have q : 270-N x 18=12 ∨ 270-N x 18=14 := by
    have := cap258 g;have := countEven x 18 (by decide);omega
  have t := (topCounts g n).2.2
  have v : 2*(3*(270-N x 18)+N x 14-32)+(parityCount x-11)^2 ≤ 64 := by rw [t];have := budget32 g;omega
  have c := duoMass g h;dsimp only at c
  rw [show 250-N x 18+deg x 18 i+deg x 18 j+(deg x 18 k+deg x 18 l)=270-N x 18-20+(deg x 18 i+deg x 18 j)+(deg x 18 k+deg x 18 l) by omega] at c
  have y := duoFilter (parityCount x) (N x 14) (∑ v, residualD x v) (∑ v, tired x v) (spare x i j k l)
    (blockPair x i j) (blockPair x k l) _ _ _ (activeRange g) q v
    (fiveTips20 g h.e) (fiveTips20 g h.f) rfl rfl c (duoNeeds g h) (duoSmall g h) (duoCross g h)
  exact ⟨by have := y.1;omega,y.2⟩

theorem cap256 (g : Good x) : N x 18 ≤ 256 := by
  by_contra! n;obtain ⟨i,j,k,l,h⟩ := getDuo g n.le;exact n.ne (duoTop g n.le h).1.symm

end A25.EvenCase