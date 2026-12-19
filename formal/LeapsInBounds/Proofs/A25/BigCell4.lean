import LeapsInBounds.Proofs.A25.TwentyOne4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma liftSizes64 (g : Good x) (q : missing x ≤ 64) (a b : J) :
    (withinCol x a b = 1 ∧ (|liftR x a b|=2 ∨ |liftR x a b|=6)) ∨
    (withinCol x a b = 0 ∧ (|liftR x a b|=0 ∨ |liftR x a b|=4 ∨ |liftR x a b|=8)) := by
  have y := (lossOne g a b).trans q; unfold loss at y
  have z := liftMod x a b
  have u : withinCol x a b = 0 ∨ withinCol x a b = 1 := by unfold withinCol; split <;> simp
  have h : -8 ≤ liftR x a b ∧ liftR x a b ≤ 8 := by
    have l : liftR x a b ^ 2 ≤ 68 := by omega
    constructor <;> by_contra! bad <;> nlinarith
  rcases le_total 0 (liftR x a b) with l|l
  · rw [abs_of_nonneg l]; omega
  rw [abs_of_nonpos l]; omega
lemma tripleBase64 (e f h u v w : ℤ) (a : (e=1 ∧ (u=2 ∨ u=6)) ∨ (e=0 ∧ (u=0 ∨ u=4 ∨ u=8)))
    (b : (f=1 ∧ (v=2 ∨ v=6)) ∨ (f=0 ∧ (v=0 ∨ v=4 ∨ v=8)))
    (c : (h=1 ∧ (w=2 ∨ w=6)) ∨ (h=0 ∧ (w=0 ∨ w=4 ∨ w=8)))
    (p : e*f=f*h) (q : f*h=h*e) :
    let r := u^2-4*e; let s := v^2-4*f; let t := w^2-4*h
    8*(u*v*w) ≤ 64*(e*f)+r*(4*(e*f)+s)+s*(4*(f*h)+t)+t*(4*(h*e)+r) := by
  rcases a with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;> rcases b with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;>
    rcases c with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;> first | decide | (solve | norm_num at p | norm_num at q)
lemma liftCell64 (g : Good x) (q : missing x ≤ 64) (a b c : J) :
    8*(liftR x a b*liftR x b c*liftR x c a) ≤ 64*same3 x a b c+liftCost x a b c+liftCost x b c a+liftCost x c a b := by
  by_cases e : a=c
  · subst c; exact (repeatBase x a b).le
  by_cases f : b=a
  · subst b; rw [same3Rot x a a c]; exact le_of_eq (by linarith only [repeatBase x a c])
  by_cases h : c=b
  · subst c; rw [← same3Rot x b a b]; exact le_of_eq (by linarith only [repeatBase x b a])
  have s := same3Rot x a b c; have t := same3Rot x b c a
  simp only [same3Eq] at s t
  have y := tripleBase64 _ _ _ _ _ _ (liftSizes64 g q a b) (liftSizes64 g q b c) (liftSizes64 g q c a) s t
  dsimp only at y; simp only [sq_abs] at y
  have z := mul_le_mul_of_nonneg_left (le_abs_self (liftR x a b*liftR x b c*liftR x c a)) (by decide : (0:ℤ) ≤ 8)
  simp only [abs_mul] at z
  simp only [liftCost,same3Eq,loss,ite_eq_right e,ite_eq_right f,ite_eq_right h,add_zero]
  exact z.trans y


end A25.EvenCase
