import LeapsInBounds.Proofs.A25.LastPair4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def clip (x : Code 54) (a b : J) := (if liftR x a b < 0 then -2 else 2)*withinCol x a b
lemma clipRev (x : Code 54) (a b : J) : clip x a b=clip x b a := by
  unfold clip withinCol; simp only [liftRev x a b,eq_comm (a:=ev x a)]
lemma clipSq (x : Code 54) (a b : J) : clip x a b ^ 2=4*(1-ev x a-ev x b+2*ev x a*ev x b) := by
  rw [← withinEq]; unfold clip withinCol; split_ifs <;> decide
lemma clipDiag (x : Code 54) (a : J) : clip x a a=2 := by norm_num [clip,withinCol,liftR,resid,diagU,tdiag]
lemma clipAbs (x : Code 54) (a b : J) : |clip x a b|=2*withinCol x a b := by
  unfold clip withinCol; split_ifs <;> decide
lemma clipLoss (g : Good x) (m : missing x=32) (a b : J) :
    (4+4*withinCol x a b)*|liftR x a b-clip x a b|=loss x a b := by
  have y := liftSizes g (by omega) a b
  have l : liftR x a b= -6 ∨ liftR x a b= -4 ∨ liftR x a b= -2 ∨ liftR x a b=0 ∨ liftR x a b=2 ∨ liftR x a b=4 ∨ liftR x a b=6 := by
    rcases le_total 0 (liftR x a b) with z|z
    · rw [abs_of_nonneg z] at y; omega
    rw [abs_of_nonpos z] at y; omega
  have v := liftMod x a b; unfold clip loss withinCol at *; split_ifs at v ⊢
  all_goals rcases l with l|l|l|l|l|l|l <;> rw [l] at v ⊢ <;> norm_num at * <;> omega
lemma clipMono (x : Code 54) (a b : J) : 0 ≤ liftR x a b*clip x a b ∧ |clip x a b| ≤ |liftR x a b| := by
  have := liftMod x a b; rw [clipAbs]; unfold clip withinCol at *; split_ifs <;> rcases le_total 0 (liftR x a b) with z|z <;> first | (rw [abs_of_nonneg z];constructor <;> omega) | (rw [abs_of_nonpos z];constructor <;> omega)
lemma clipCell (g : Good x) (m : missing x=32) (a b c : J) :
    8*(liftR x a b*liftR x b c*liftR x c a) ≤
    8*(clip x a b*clip x b c*clip x c a)+liftCost x a b c+liftCost x b c a+liftCost x c a b := by
  let u := liftR x a b*liftR x b c*liftR x c a
  let v := clip x a b*clip x b c*clip x c a
  have h : |v| = 8*same3 x a b c := by
    unfold v; rw [abs_mul,abs_mul,clipAbs,clipAbs,clipAbs,same3Eq]
    unfold withinCol; split_ifs <;> first | decide | (exfalso; grind)
  have z : |v| ≤ |u| := by
    unfold u v; simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (clipMono x a b).2 (clipMono x b c).2 (abs_nonneg _) (abs_nonneg _))
      (clipMono x c a).2 (abs_nonneg _) (by positivity)
  have p : 0 ≤ u*v := by
    unfold u v; convert mul_nonneg (mul_nonneg (clipMono x a b).1 (clipMono x b c).1) (clipMono x c a).1 using 1; ring
  have y : 0 ≤ liftCost x a b c+liftCost x b c a+liftCost x c a b := by
    have l (i j k : J) : 0 ≤ liftCost x i j k := by
      unfold liftCost; apply mul_nonneg (lossSize x i j).1
      rw [same3Eq]; split
      · rename_i e; subst k; rw [lossSymm x j i]; unfold withinCol; split_ifs <;> omega
      have := (lossSize x j k).1; unfold withinCol; split_ifs <;> omega
    exact add_nonneg (add_nonneg (l a b c) (l b c a)) (l c a b)
  have t := liftCell64 g (by omega) a b c
  change 8*u ≤ 8*v+_+_+_
  change 8*u ≤ _ at t
  rcases le_total 0 v with l|l
  · rw [abs_of_nonneg l] at h; omega
  by_cases w : v=0
  · rw [w,abs_zero] at h; omega
  have : u ≤ 0 := by by_contra! bad; exact (not_lt_of_ge p) (mul_neg_of_pos_of_neg bad (by omega))
  rw [abs_of_nonpos this,abs_of_nonpos l] at z; omega

end A25.EvenCase