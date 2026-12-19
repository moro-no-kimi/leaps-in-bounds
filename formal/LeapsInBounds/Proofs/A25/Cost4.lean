import LeapsInBounds.Proofs.A25.Loss4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def liftCost (x : Code 54) (a b c : J) := loss x a b *
  (4*same3 x a b c + loss x b c + if a=c then 16-8*withinCol x a b-loss x a b else 0)
lemma same3Eq (x : Code 54) (a b c : J) : same3 x a b c = withinCol x a b * withinCol x b c := by
  unfold same3 withinCol
  rcases classVal x a with e|e <;> rcases classVal x b with f|f <;> rcases classVal x c with h|h <;> rw [e,f,h] <;> decide
lemma same3Rot (x : Code 54) (a b c : J) : same3 x a b c = same3 x b c a := by unfold same3; ring
lemma liftSizes (g : Good x) (q : missing x ≤ 56) (a b : J) :
    (withinCol x a b = 1 ∧ (|liftR x a b|=2 ∨ |liftR x a b|=6)) ∨
    (withinCol x a b = 0 ∧ (|liftR x a b|=0 ∨ |liftR x a b|=4)) := by
  have y := (lossOne g a b).trans q; unfold loss at y
  have z := liftMod x a b
  have u : withinCol x a b = 0 ∨ withinCol x a b = 1 := by unfold withinCol; split <;> simp
  have h : -7 ≤ liftR x a b ∧ liftR x a b ≤ 7 := by
    have l : liftR x a b ^ 2 ≤ 60 := by omega
    constructor <;> by_contra! bad <;> nlinarith
  rcases le_total 0 (liftR x a b) with l|l
  · rw [abs_of_nonneg l]; omega
  rw [abs_of_nonpos l]; omega
lemma tripleBase (e f h u v w : ℤ) (a : (e=1 ∧ (u=2 ∨ u=6)) ∨ (e=0 ∧ (u=0 ∨ u=4)))
    (b : (f=1 ∧ (v=2 ∨ v=6)) ∨ (f=0 ∧ (v=0 ∨ v=4)))
    (c : (h=1 ∧ (w=2 ∨ w=6)) ∨ (h=0 ∧ (w=0 ∨ w=4)))
    (p : e*f=f*h) (q : f*h=h*e) :
    let r := u^2-4*e; let s := v^2-4*f; let t := w^2-4*h
    8*(u*v*w) ≤ 64*(e*f)+r*(4*(e*f)+s)+s*(4*(f*h)+t)+t*(4*(h*e)+r) := by
  rcases a with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> rcases b with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    rcases c with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> first | decide | (solve | norm_num at p | norm_num at q)
lemma repeatBase (x : Code 54) (a b : J) :
    8*(liftR x a b*liftR x b a*liftR x a a) = 64*same3 x a b a+liftCost x a b a+liftCost x b a a+liftCost x a a b := by
  by_cases n : a=b
  · subst b; simp [liftCost,lossDiag,same3Eq,liftR,diagU,resid,tdiag,withinCol]
  have h : withinCol x b a = withinCol x a b := by unfold withinCol; simp only [eq_comm (a:=ev x a)]
  simp only [liftCost,lossDiag,same3Eq,ite_true,ite_eq_right n,ite_eq_right (Ne.symm n),lossSymm x b a,
    liftRev x b a,h,show withinCol x a a = 1 by simp [withinCol],show liftR x a a = 2 by simp [liftR,resid,diagU,tdiag]]
  unfold loss; unfold withinCol; split_ifs <;> ring
lemma liftCell (g : Good x) (q : missing x ≤ 56) (a b c : J) :
    8*(liftR x a b*liftR x b c*liftR x c a) ≤ 64*same3 x a b c+liftCost x a b c+liftCost x b c a+liftCost x c a b := by
  by_cases e : a=c
  · subst c; exact (repeatBase x a b).le
  by_cases f : b=a
  · subst b; rw [same3Rot x a a c]; exact le_of_eq (by linarith only [repeatBase x a c])
  by_cases h : c=b
  · subst c; rw [← same3Rot x b a b]; exact le_of_eq (by linarith only [repeatBase x b a])
  have s := same3Rot x a b c; have t := same3Rot x b c a
  simp only [same3Eq] at s t
  have y := tripleBase _ _ _ _ _ _ (liftSizes g q a b) (liftSizes g q b c) (liftSizes g q c a) s t
  dsimp only at y; simp only [sq_abs] at y
  have z := mul_le_mul_of_nonneg_left (le_abs_self (liftR x a b*liftR x b c*liftR x c a)) (by decide : (0:ℤ) ≤ 8)
  simp only [abs_mul] at z
  simp only [liftCost,same3Eq,loss,ite_eq_right e,ite_eq_right f,ite_eq_right h,add_zero]
  exact z.trans y

end A25.EvenCase