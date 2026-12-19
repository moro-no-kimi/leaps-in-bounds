import LeapsInBounds.Proofs.A25.NoLight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma blindNorm (g : Good x) (d : deg x 18 i=4) (y : blind x i a=1) :
    ∀ b, b ≠ a → 2*X x i b+Y x i b=0 := by
  have h := (shell_card x i 18).trans d
  have e (j : I) (hj : j ∈ shell x i 18) : dot x i j= -11 := by rw [dot_dist,(mem_filter.mp hj).2];decide
  have t (b : J) : (2*X x i b+Y x i b)^2 = 4+4*(X x i b*vec x (shell x i 18) b)+vec x (shell x i 18) b^2 := by
    unfold Y;rw [add_sq,mul_pow,Xsq];ring
  have q : (∑ b, (2*X x i b+Y x i b)^2)≤36 := by
    simp only [t,sum_add_distrib,← mul_sum,rowVec,sum_congr rfl e,sum_const,nsmul_eq_mul,h,card_univ,Fintype.card_fin]
    have z := vecBound g (shell x i 18);rw [h] at z;norm_num at z ⊢;omega
  have z : Y x i a=4*X x i a := by unfold blind at y;rw [d] at y;split at y <;> omega
  intro b n
  have r := sum_le_sum_of_subset_of_nonneg (f:=fun c => (2*X x i c+Y x i c)^2)
    (subset_univ ({b,a} : Finset J)) (fun _ _ _ => sq_nonneg _)
  have v := r.trans q;rw [sum_pair n,z,← add_mul,mul_pow,Xsq] at v
  nlinarith only [v]
lemma blindFour (g : Good x) (d : deg x 18 i=4) (y : blind x i a=1) : deg x 16 i=0 := by
  apply sum_eq_zero;intro j _;unfold E;rw [ite_eq_right];intro e
  have t (v : I) (hv : v ∈ shell x i 18) : dot x j v ≤ 1 :=
    dotMax g (by rintro rfl;have := (mem_filter.mp hv).2;omega)
  have r := sum_le_sum t
  rw [sum_const,nsmul_eq_mul,shell_card,d,← rowVec] at r
  have w : ∑ b, X x j b*(2*X x i b+Y x i b) = X x j a*(2*X x i a+Y x i a) := by
    rw [sum_eq_single_of_mem a (mem_univ _)]
    intro b _ n;rw [blindNorm g d y b n,mul_zero]
  have q : ∑ b, X x j b*(2*X x i b)=2*dot x j i := by
    unfold dot;rw [mul_sum];apply sum_congr rfl;intro b _;ring
  simp only [mul_add,sum_add_distrib,q,dot_dist,Dsymm x j i,e] at w
  have z : Y x i a=4*X x i a := by unfold blind at y;rw [d] at y;split at y <;> omega
  unfold Y at w z;rw [z] at w
  rcases Xpm x i a with h|h <;> rcases Xpm x j a with l|l <;> rw [h,l] at w <;> omega

lemma signedUpper4 (x : Code 54) (i : I) : 2*H x i ≤ A x := by
  have z (a : J) : 2*(X x i a*s x a) ≤ s x a ^ 2 := by
    have h : s x a ≤ -2 ∨ s x a = 0 ∨ 2 ≤ s x a := by rw [s_eq]; omega
    rcases Xpm x i a with y|y <;> rw [y] <;> rcases h with p|p|p <;> nlinarith only [p]
  simpa only [H,A,← mul_sum] using (sum_le_sum (s:=univ) (fun a _ => z a))

end A25.EvenCase
