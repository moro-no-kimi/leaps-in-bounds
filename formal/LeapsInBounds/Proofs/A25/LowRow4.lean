import LeapsInBounds.Proofs.A25.DimGrid4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma blindOne (g : Good x) (d : 2 ≤ deg x 18 i) : (∑ a, blind x i a) ≤ 1 := by
  have cap := cap18 g i
  have z := shell_card x i 18
  by_cases h : deg x 18 i=5
  · have v (a : J) (_ : a ∈ univ) : blind x i a=0 := by
      have := sat18 g h a;have := Xpm x i a;unfold blind;rw [h];split <;> omega
    rw [sum_eq_zero v];decide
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
  unfold b at lim
  rcases (show deg x 18 i=2 ∨ deg x 18 i=3 ∨ deg x 18 i=4 by omega) with v|v|v <;> rw [v] at lim <;> norm_num at lim <;> omega


lemma blindAll (g : Good x) (short : ∀ i j, D x i j<20) :
    parityCount x ≤ ∑ i, ∑ a, blind x i a := by
  have y (a : J) (_ : a ∈ univ) : ev x a ≤ ∑ i, blind x i a := by
    rcases classVal x a with e|e
    · rw [e];exact sum_nonneg fun i _ => blindNN x i a
    obtain ⟨u,hu,m⟩ := oddSite x a e
    have l := noLight g short hu m;unfold lightBank at l;push Not at l
    obtain ⟨i,hi,r⟩ := l
    have b := single_le_sum (s:=univ) (f:=fun i => blind x i a) (fun i _ => blindNN x i a) (mem_univ i)
    rwa [e,← blindTip hi r]
  have t := sum_le_sum y;rw [sum_comm] at t;exact t

/-- With no far edges a hypothetical code must have an isolated row
    or a leaf of the distance-18 graph. -/
theorem lowRow (g : Good x) (short : ∀ i j, D x i j<20) : ∃ i, deg x 18 i≤1 := by
  by_contra! n;have d (i : I) : 2 ≤ deg x 18 i := by have := n i;omega
  obtain ⟨k,q,_,_⟩ := dimTight g short d
  have h (i : I) (_ : i ∈ univ) : 2*(∑ a, blind x i a) ≤ deficit x i := by
    by_cases e : deg x 18 i=4
    · rw [sum_eq_zero (fun a _ => dimClear g short d e a),mul_zero];exact defPos4 g i
    have := blindCount g (d i);have := blindOne g (d i);unfold deficit at *;have := cap18 g i;omega
  have y := sum_le_sum h;rw [← mul_sum,deficitSum4] at y
  have := blindAll g short;omega

end A25.EvenCase
