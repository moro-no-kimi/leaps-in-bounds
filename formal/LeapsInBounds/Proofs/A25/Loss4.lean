import LeapsInBounds.Proofs.A25.Spin4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def parityCount (x : Code 54) := ∑ a, ev x a
def withinCol (x : Code 54) (a b : J) : ℤ := if ev x a=ev x b then 1 else 0
def loss (x : Code 54) (a b : J) := liftR x a b ^ 2-4*withinCol x a b
def missing (x : Code 54) := B x - (4*parityCount x ^ 2 - 100*parityCount x + 1200)
lemma classVal (x : Code 54) (a : J) : ev x a=0 ∨ ev x a=1 := by unfold ev; omega
lemma withinEq (x : Code 54) (a b : J) : withinCol x a b = 1-ev x a-ev x b+2*ev x a*ev x b := by
  unfold withinCol; rcases classVal x a with h|h <;> rcases classVal x b with l|l <;> rw [h,l] <;> decide
lemma lossDiag (x : Code 54) (a : J) : loss x a a = 0 := by simp [loss,liftR,diagU,withinCol,resid,tdiag]
lemma lossSymm (x : Code 54) (a b : J) : loss x a b = loss x b a := by
  unfold loss withinCol; rw [liftRev]; simp only [eq_comm (a:=ev x a)]
lemma liftMod (x : Code 54) (a b : J) : liftR x a b % 4 = 2*withinCol x a b := by
  by_cases h : a=b
  · subst b; simp [liftR,diagU,withinCol,resid,tdiag]
  simp only [liftR,diagU,withinCol,resid,ite_eq_right h,t_eq,ev]
  split_ifs <;> omega
lemma lossSize (x : Code 54) (a b : J) : 0 ≤ loss x a b ∧
    (loss x a b ≠ 0 → 16+16*withinCol x a b ≤ loss x a b) := by
  have z := liftMod x a b; unfold loss; unfold withinCol at *; split_ifs at z ⊢
  · have k : liftR x a b ≤ -6 ∨ liftR x a b = -2 ∨ liftR x a b = 2 ∨ 6 ≤ liftR x a b := by omega
    rcases k with k|k|k|k <;> first | (rw [k]; decide) | (have : 36 ≤ liftR x a b ^ 2 := (by nlinarith only [k]); omega)
  have k : liftR x a b ≤ -4 ∨ liftR x a b = 0 ∨ 4 ≤ liftR x a b := by omega
  rcases k with k|k|k <;> first | (rw [k]; decide) | (have : 16 ≤ liftR x a b ^ 2 := (by nlinarith only [k]); omega)
lemma lossTotal (g : Good x) : ∑ a, ∑ b, loss x a b = 2*missing x := by
  have e (a b : J) : liftR x a b ^ 2 = resid x a b ^ 2 + if a=b then 4 else 0 := by
    by_cases l : a=b
    · subst b; simp [liftR,resid,diagU,tdiag]
    simp [liftR,diagU,l]
  simp only [loss,e,withinEq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,sumResid g,missing,parityCount];ring
lemma lossRow (g : Good x) (a : J) : ∑ b, loss x a b ≤ missing x := by
  let F (b : J) := ∑ c, loss x b c
  have h (b : J) (_ : b ∈ univ) : loss x a b ≤ F b - (if a=b then F a else 0) := by
    split
    · subst b; rw [lossDiag]; omega
    rw [sub_zero,lossSymm]; exact single_le_sum (f:=loss x b) (fun c _ => (lossSize x b c).1) (mem_univ a)
  have u := sum_le_sum h; rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ a)] at u
  unfold F at u; rw [lossTotal g] at u; omega
lemma lossOne (g : Good x) (a b : J) : loss x a b ≤ missing x :=
  (single_le_sum (f:=loss x a) (fun c _ => (lossSize x a c).1) (mem_univ b)).trans (lossRow g a)

end A25.EvenCase