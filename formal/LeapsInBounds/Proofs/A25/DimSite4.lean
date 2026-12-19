import LeapsInBounds.Proofs.A25.LightPrice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

def blind (x : Code 54) (i : I) (a : J) : ℤ := if Y x i a=deg x 18 i*X x i a then 1 else 0
def opposite4 (x : Code 54) (i : I) (a : J) : ℤ := if Y x i a= -4*X x i a then 1 else 0
lemma blindNN (x : Code 54) (i : I) (a : J) : 0 ≤ blind x i a := by unfold blind;split <;> decide
lemma blindTip (n : i ∈ bank x a u) (t : ∀ j ∉ bank x a u, D x i j < 18) : blind x i a=1 := by
  have e (j : I) (hj : j ∈ shell x i 18) : X x j a=X x i a := by
    have h : j ∈ bank x a u := by by_contra q;have := t j q;have := (mem_filter.mp hj).2;omega
    exact (onBank.mp h).trans (onBank.mp n).symm
  unfold blind Y vec;rw [sum_congr rfl e,sum_const,nsmul_eq_mul,shell_card,ite_eq_left rfl]
lemma blindCount (g : Good x) (d : 2 ≤ deg x 18 i) : (∑ a, blind x i a) ≤ deficit x i := by
  have cap := cap18 g i
  have z := shell_card x i 18
  by_cases h : deg x 18 i=5
  · have v (a : J) (_ : a ∈ univ) : blind x i a=0 := by
      have := sat18 g h a;have := Xpm x i a;unfold blind;rw [h];split <;> omega
    rw [sum_eq_zero v];exact defPos4 g i
  let b : ℤ := if deg x 18 i=3 then 2 else 1
  have odd : (b+(shell x i 18).card)%2=1 := by unfold b;split <;> omega
  have r (a : J) (_ : a ∈ univ) : 1+(if deg x 18 i=2 then 8 else 24)*blind x i a ≤ (b*X x i a+vec x (shell x i 18) a)^2 := by
    unfold blind;by_cases v : Y x i a=deg x 18 i*X x i a
    · rw [ite_eq_left v]
      change _ ≤ (b*X x i a+Y x i a)^2
      rw [v,← add_mul,mul_pow,Xsq]
      unfold b;rcases (show deg x 18 i=2 ∨ deg x 18 i=3 ∨ deg x 18 i=4 by omega) with y|y|y <;> rw [y] <;> decide
    have y := vecParity x (shell x i 18) a
    rw [ite_eq_right v,mul_zero,add_zero]; apply sq_ge_one_of_odd
    rcases Xpm x i a with e|e <;> rw [e] <;> omega
  have lim := (sum_le_sum r).trans (starSOS g i _ (Subset.refl _) b odd).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,z] at lim
  unfold deficit;unfold b at lim
  rcases (show deg x 18 i=2 ∨ deg x 18 i=3 ∨ deg x 18 i=4 by omega) with v|v|v <;> rw [v] at lim <;> norm_num at lim <;> omega

end A25.EvenCase