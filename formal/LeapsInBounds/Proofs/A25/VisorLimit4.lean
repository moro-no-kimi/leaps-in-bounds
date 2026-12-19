import LeapsInBounds.Proofs.A25.VisorDark4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma masks252 (g : Good x) (n : N x 18=252) :
    Slack x=6 ∧ ((N x 20=2 ∧ N x 22=2) ∨ (N x 20=6 ∧ N x 22=0)) := by
  have := twoFarPairs g;have := (flatTotals g).1;have := extraFar g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackTotal g;omega

theorem no252 (g : Good x) (n : N x 18=252) : False := by
  have c := slackCap g;have := scoreNoLast g;have j := (scoreFloor g).1
  have k := activeRange g;have b := budget32 g
  obtain ⟨s,t⟩ := masks252 g n
  have z := zenBound g s.le
  have y := visorSingle g (by omega) (by omega)
  have y2 : N x 14+(∑ v, residualD x v)<20 → 4*parityCount x ≤ 2*((∑ v, rays x v)+5*(∑ v, zen x v))+6*N x 22 :=
    fun h => visorMulti g (.inr (.inl ⟨rfl,h⟩) : darkNeed x 2)
  have y4 : N x 14+(∑ v, residualD x v)<10 → 8*parityCount x ≤ 2*((∑ v, rays x v)+5*(∑ v, zen x v))+6*N x 22 :=
    fun h => visorMulti g (.inr (.inr ⟨rfl,h⟩) : darkNeed x 4)
  rcases (show parityCount x=5 ∨ parityCount x=7 ∨ parityCount x=9 by omega) with p|p|p <;>
    rw [p] at b <;> norm_num at b <;> omega

theorem cap250 (g : Good x) : N x 18 ≤ 250 := by
  have := cap252 g;have := countEven x 18 (by decide);have : N x 18≠252 := no252 g;omega

end A25.EvenCase
