import LeapsInBounds.Proofs.A25.Crown4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem circSquare (g : Good x) :
    32*circ x+(∑ a, (s x a-linX x (crown x) a)^2) ≤ circ x^2+4*(parityCount x+N x 14) := by
  have b := selectSquare g (crown01 x)
  have h := sum_le_sum (s:=univ) fun i _ => crownRow g i
  rw [← mul_sum,pairSum g,sum_add_distrib,← mul_sum,pairSum g (fun i => crown x i*H x i),
    pairSum g (fun i => crown x i*deg x 14 i)] at h
  simp only [crownGap g,sub_mul,one_mul,mul_assoc (2:ℤ),sum_sub_distrib,← mul_sum,flatGrid g] at b
  unfold N circ;linarith only [h,b]
lemma circPrice (g : Good x) : 32*circ x ≤ circ x^2+4*(parityCount x+N x 14) := by
  have p := sum_nonneg (s:=univ) fun a _ => sq_nonneg (s x a-linX x (crown x) a)
  exact (le_add_of_nonneg_right p).trans (circSquare g)
lemma budget43 (g : Good x) : S x+parityCount x ≤ 43 := by
  by_contra! u;nlinarith only [u,budget32 g,sq_nonneg (parityCount x-12),show S x+parityCount x≥44 by omega]
lemma circCeiling (g : Good x) : circ x ≤ 12 ∧ 2*(parityCount x+N x 14)+3*Slack x ≤ 86+N x 20 ∧ N x 20 ≤ 12 := by
  have := scoreNoLast g;have := (flatTotals g).1;have := rate238 g;have := budget43 g;have := slackTotal g
  have := (circFit g).2;have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i);omega
lemma circCost (g : Good x) (h : 8 ≤ circ x) : 48 ≤ parityCount x+N x 14 := by
  nlinarith only [circPrice g,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (circCeiling g).1)]
theorem circCap (g : Good x) : circ x ≤ 6 := by
  by_contra! v;have := circEven g;have h := circCost g (by omega)
  obtain ⟨m,y,r⟩ := circCeiling g;have := circFit g;have := (flatTotals g).1;have := slackTotal g
  have := countEven x 20 (by decide);have l : 10 ≤ circ x := by omega
  have : 55 ≤ parityCount x+N x 14 := by
    nlinarith only [circPrice g,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m)]
  omega

end A25.EvenCase
