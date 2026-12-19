import LeapsInBounds.Proofs.A25.Cross4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m}

def resid (x : Code m) (a b : J) : ℤ := t x a b - if a=b then (m:ℤ) else 0
lemma sumResid (g : Good x) : ∑ a, ∑ b, resid x a b ^ 2 = 2*B x := by
  have e (a b : J) : resid x a b ^ 2 = t x a b ^ 2 - if a=b then (m:ℤ)^2 else 0 := by
    unfold resid; by_cases h : a=b
    · subst b; simp [tdiag]
    simp [h]
  have u := energy_eq g
  simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold energy at u; linarith
lemma sumProject (x : Code m) :
    ∑ a, ∑ b, t x a b * (s x a*s x b) = ∑ i, H x i ^ 2 := by
  simp only [t,sum_mul]; rw [sum_comm (s:=univ) (t:=univ) (f:=fun a b => ∑ i, X x i a * X x i b * (s x a * s x b))]
  simp_rw [show ∀ b, (∑ a, ∑ i, X x i a * X x i b * (s x a * s x b)) =
      ∑ i, ∑ a, X x i a * X x i b * (s x a * s x b) from fun _ => sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro i _
  unfold H; rw [sq,sum_mul_sum]; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _; ring
lemma resProject (x : Code m) :
    ∑ a, ∑ b, resid x a b * (s x a*s x b) = ∑ i, H x i ^ 2 - (m:ℤ)*A x := by
  simp only [resid,sub_mul,sum_sub_distrib,sumProject,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,← mul_sum,A,sq]
lemma projSq (x : Code m) : ∑ a, ∑ b, s x a ^ 2 * s x b ^ 2 = A x ^ 2 := by
  unfold A; rw [sq,sum_mul_sum]
/-- Complete the square in the column Gram deviation and the rank-one matrix of column sums. -/
theorem spread (g : Good x) (r : ℤ) :
    (2*r*(m:ℤ)-r^2-B x*2)*A x ≤ 2*r*(∑ i, H x i ^ 2) := by
  have h (a b : J) : 0 ≤ A x ^ 2 * resid x a b ^ 2 + 2*r*A x * (resid x a b * (s x a*s x b)) +
      r^2*(s x a ^ 2*s x b ^ 2) := by
    nlinarith only [sq_nonneg (A x * resid x a b + r*(s x a*s x b))]
  have z := sum_nonneg (s:=univ) (fun a _ => sum_nonneg (s:=univ) (fun b _ => h a b))
  simp only [sum_add_distrib,← mul_sum,sumResid g,resProject] at z
  have hs : ∑ a, s x a ^ 2 = A x := rfl
  rw [hs,← sum_mul,hs] at z
  have a : 0 ≤ A x := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases a.eq_or_lt with ha|ha
  · have allzero (k : J) : s x k = 0 := by
      have w := single_le_sum (s:=univ) (f:=fun b => s x b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
      rw [hs,← ha] at w; nlinarith
    rw [← ha]; simp [H,allzero]
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [z]
end A25.EvenCase
