import LeapsInBounds.Proofs.A25.Tight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma resRev (x : Code 54) (a b : J) : resid x a b = resid x b a := by
  unfold resid; rw [tRev]; simp only [eq_comm (a:=a)]
lemma tightProduct (g : Good x) (b : B x = 576) (a c d : J) :
    2*(resid x a c * resid x c d * resid x d a) + (if c=d then 4*resid x a c ^ 2 else 0) ≤
    resid x a c ^ 2 * resid x a d ^ 2 := by
  rw [resRev x d a]
  by_cases h : c=d
  · subst d; rw [show resid x c c = 0 by simp [resid,tdiag],ite_eq_left rfl]
    rcases (tightRow g b a).2 c with y|y|y <;> rw [y] <;> decide
  rw [ite_eq_right h]
  rcases (tightRow g b a).2 c with y|y|y <;> rcases (tightRow g b a).2 d with z|z|z <;>
    rcases (tightRow g b c).2 d with p|p|p <;> rw [y,z,p] <;> decide

theorem tightCubic (g : Good x) (b : B x = 576) : cyc (resid x) (resid x) (resid x) ≤ 25344 := by
  have l (a : J) : (∑ c, ∑ d, resid x a c ^ 2 * resid x a d ^ 2) ≤ 48*∑ c, resid x a c ^ 2 := by
    simp only [← mul_sum,← sum_mul]
    exact mul_le_mul_of_nonneg_right (tightRow g b a).1 (sum_nonneg (fun _ _ => sq_nonneg _))
  have y := sum_le_sum (s:=univ) (fun a _ => (sum_le_sum (s:=univ) (fun c _ =>
    sum_le_sum (s:=univ) (fun d _ => tightProduct g b a c d))).trans (l a))
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sumResid g,b] at y
  unfold cyc; omega

theorem triangleDemand (g : Good x) (d : N x 18 = 270) (b : N x 14 = 30) (c : N x 16 = 100) :
    720 < cyc (gap x) (gap x) (gap x) := by
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  rw [b,c] at ea; rw [ea,b] at eb; norm_num at ea eb
  have u := cubicIdentity g; have r := tightCubic g eb
  have y := globalStarCut g d 13; unfold capEnergy at y; rw [ea,eb,b,c] at y; omega

end A25.EvenCase
