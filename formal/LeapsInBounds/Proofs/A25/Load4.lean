import LeapsInBounds.Proofs.A25.Wedges4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma gapSum (g : Good x) (i : I) :
    (∑ a, vec x (shell x i 14) a ^ 2) = deg x 14 i ^ 2 + 24*deg x 14 i - 4*wedge x i := by
  simp only [sq,crossVec,gapLine g,diagU,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_ite_eq,sum_const,nsmul_eq_mul,shell_card,mul_one,wedge]
  simp [show ∑ j ∈ shell x i 14, (if j ∈ shell x i 14 then (1:ℤ) else 0) = deg x 14 i by simp [shell_card]]
lemma gapSOS (g : Good x) (i : I) (r : ℤ) :
    4*wedge x i + 25*((r+deg x 14 i)%2) ≤ deg x 14 i ^ 2+24*deg x 14 i-6*r*deg x 14 i+25*r^2 := by
  let T := shell x i 14
  have h (a : J) : (r+deg x 14 i)%2 ≤ 2*r*(X x i a*vec x T a)+r^2+vec x T a^2 := by
    have z : (r+deg x 14 i)%2 ≤ (r*X x i a+vec x T a)^2 := by
      rcases Int.emod_two_eq_zero_or_one (r+deg x 14 i) with u|u
      · rw [u]; exact sq_nonneg _
      rw [u]; apply sq_ge_one_of_odd; have l := vecParity x T a; unfold T at *; rw [shell_card] at l
      rcases Xpm x i a with b|b <;> rw [b] <;> omega
    rw [add_sq,mul_pow,Xsq] at z; linarith only [z]
  have l := sum_le_sum (s:=univ) (fun a _ => h a)
  have y (j : I) (hj : j ∈ shell x i 14) : dot x i j = -3 := by rw [dot_dist,(mem_filter.mp hj).2]; decide
  unfold T at l
  simp only [sum_add_distrib,← mul_sum,rowVec,gapSum g,sum_congr rfl y,sum_const,nsmul_eq_mul,shell_card,
    card_univ,Fintype.card_fin,Nat.cast_ofNat] at l; nlinarith only [l]
lemma gapSmall (g : Good x) (d : N x 18 = 270) (i : I) :
    wedge x i ≤ 3*deg x 14 i*(deg x 14 i-1) := by
  have h (j : I) (hj : j ∈ shell x i 14) : ∑ k ∈ shell x i 14, gap x j k ≤ 3*(deg x 14 i-1) := by
    have z (k : I) (_ : k ∈ shell x i 14) : gap x j k ≤ 3-(if j=k then 3 else 0) := by
      rcases regularLengths g d j k with e|e|e|e|e
      · subst k; simp [gap]
      all_goals unfold gap; split <;> omega
    apply (sum_le_sum z).trans; rw [sum_sub_distrib,sum_const,nsmul_eq_mul,shell_card,sum_ite_eq,ite_eq_left hj]; omega
  apply (sum_le_sum h).trans; rw [sum_const,nsmul_eq_mul,shell_card]; exact le_of_eq (by ring)

end A25.EvenCase