import LeapsInBounds.Proofs.A25.PlainResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma bankProjection (x : Code 54) (hu : u=1 ∨ u= -1) (a b : J) :
    2*vec x (bank x a u) b=s x b+u*t x a b := by
  have h (i : I) : (if X x i a=u then 2*X x i b else 0)=X x i b+u*(X x i a*X x i b) := by
    rcases hu with rfl|rfl <;> rcases Xpm x i a with q|q <;> rw [q] <;> norm_num [two_mul]
  have y := sum_congr (s₁:=univ) rfl fun i _ => h i
  rw [← sum_filter,← mul_sum,sum_add_distrib,← mul_sum] at y;exact y
lemma projectionTop (g : Good x) (h : missing x=0) (hu : u=1 ∨ u= -1)
    (m : (bank x a u).card=28) : (∑ b, vec x (bank x a u) b ^ 2) ≤ 780+4*parityCount x := by
  have e : ev x a=1 := by
    have := s_eq x a;have z := bankSize x a hu;rw [m] at z;norm_num at z
    unfold ev;rcases hu with rfl|rfl <;> omega
  have r (b : J) (_ : b ∈ univ) : vec x (bank x a u) b ^ 2 ≤ (if a=b then (780:ℤ) else 0)+4*ev x b := by
    have p := bankProjection x hu a b
    by_cases n : a=b
    · subst b;rw [e,ite_eq_left rfl];rw [tdiag] at p
      have z := bankSize x a hu;rw [m] at z;norm_num at z
      have bnd : -28≤vec x (bank x a u) a ∧ vec x (bank x a u) a≤28 := by rcases hu with rfl|rfl <;> omega
      nlinarith only [bnd.1,bnd.2]
    have y := neatCell g h a b
    simp only [liftR,resid,diagU,ite_eq_right n,sub_zero,mul_zero,add_zero,e] at y
    rw [ite_eq_right n,zero_add]
    have := s_eq x b
    rcases classVal x b with z|z
    · rw [z];rw [z] at y;norm_num at y
      have r : s x b=0 := by have := flatCol g b;unfold ev at z;omega
      rw [r,y] at p;rw [show vec x (bank x a u) b=0 by omega];decide
    rw [z] at y ⊢;norm_num at y
    have sy : t x a b=2 ∨ t x a b= -2 := by
      have : (t x a b-2)*(t x a b+2)=0 := by nlinarith only [y]
      rcases mul_eq_zero.mp this with l|l <;> omega
    have bnd : -2≤vec x (bank x a u) b ∧ vec x (bank x a u) b≤2 := by
      have := flatCol g b;rcases hu with rfl|rfl <;> omega
    nlinarith only [bnd.1,bnd.2]
  have q := sum_le_sum r
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← mul_sum] at q;exact q

end A25.EvenCase