import LeapsInBounds.Proofs.A25.PairArith4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem noTwoShort (g : Good x) (a : N x 20=4) (b : N x 22=0) : False := by
  obtain ⟨i,j,k,l,h⟩ := getTwo g ⟨a,b⟩
  have t := scoreNoLast g; rw [a,b] at t
  have B0 : 0 ≤ N x 14 := sum_nonneg fun v _ => deg_nn x 14 v
  have q : 270-N x 18=16 ∨ 270-N x 18=18 ∨ 270-N x 18=20 := by
    have := cap254 g;have := countEven x 18 (by decide);have := (scoreFloor g).1;omega
  have v : 2*(3*(270-N x 18)+N x 14-32)+(parityCount x-11)^2 ≤ 64 := by have := budget32 g;omega
  have p := pairSlope _ (blockPair x i j) (fiveTips20 g h.e) rfl
  have r := pairSlope _ (blockPair x k l) (fiveTips20 g h.f) rfl
  refine pairArith _ _ (∑ v, residualD x v) (∑ v, tired x v) (spare x i j k l)
    (blockPair x i j+blockPair x k l) _ _ (activeRange g) q v B0 ?_ ?_ ?_ (duoTall g h) ?_ ?_
  · omega
  · omega
  · omega
  · rw [mul_add,← add_assoc];exact duoHard g h
  · rw [mul_add,← add_assoc];exact duoTight g h

theorem extraFar (g : Good x) : 6 ≤ N x 20 ∨ 2 ≤ N x 22 := by
  have := twoFarPairs g;have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  by_contra! z;exact noTwoShort g (by omega) (by omega)

end A25.EvenCase
