import LeapsInBounds.Proofs.A25.OpenGates4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma farCount (x : Code 54) (i j : I) (h : 20 ≤ D x i j) : 2 ≤ N x (D x i j) := by
  have t : 1 ≤ N x (D x i j) := (degHere x i j).trans (single_le_sum (fun a _ => deg_nn x (D x i j) a) (mem_univ i))
  have := countEven x (D x i j) (by omega);omega

theorem twoFarPairs (g : Good x) : 4 ≤ N x 20+N x 22 := by
  by_contra! small
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have c := cap260 g;have a := countEven x 18 (by decide)
  have b := budget32 g;rw [scoreNoLast g] at b
  obtain ⟨i,j,t|t⟩ := middleEdge g
  · have e : 20 ≤ D x i j := t.ge
    have f := farCount x i j e;rw [t] at f
    have q := openGate g e;rw [t,show (25:ℤ)-20=5 by decide] at q
    have := deg_nn x 18 i;have := deg_nn x 18 j
    exact gateShort _ _ _ _ _ _ _ (270-N x 18) q (by omega) (by omega) (by omega) (by omega) (by omega)
      (fiveTips20 g t) rfl
  have e : 20 ≤ D x i j := by omega
  have f := farCount x i j e;rw [t] at f
  have q := openGate g e
  have d := ((isoInfo g e).2.1 t).2
  have v := ((isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e)).2.1 (by rw [Dsymm,t])).2
  have z : blockPair x i j=2 := by rw [blockPair,d,v];decide
  rw [t,show (25:ℤ)-22=3 by decide,z] at q
  have w : N x 18 ≠260 := fun n => noLong260 g n t
  exact gateLong _ _ _ _ _ (270-N x 18) q (by omega) (by omega) (by omega) (by omega)

lemma at260 (g : Good x) (n : N x 18=260) : N x 20=4 ∧ N x 22=0 ∧ N x 14=S x+2 := by
  have := (flatTotals g).1;have := twoFarPairs g;have := scoreNoLast g
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i);omega

end A25.EvenCase