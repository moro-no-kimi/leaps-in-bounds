import LeapsInBounds.Proofs.A25.PulseClean4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

/-- Every nonnegative weight paying four per saturated clean row has mass at least 88. -/
lemma rootPrice (g : Good x) (h : I → ℤ) (lo : ∀ v, 0 ≤ h v) (m : ∀ v, leanRoot x v → 4 ≤ h v) :
    88 ≤ ∑ v, h v := by
  let r : ℤ := if S x ≤ 14 then 8 else 4
  have b (v : I) : 8 ≤ h v+h (mate x v)+r*(score x v+score x (mate x v)) := by
    have := lo v;have := lo (mate x v)
    rcases matchCases x v with ⟨q,z⟩|u
    · have d := cap18 g v;have t := deg_nn x 14 v
      rw [q,solo x z];unfold deficit
      by_cases w : deg x 18 v=5 ∧ deg x 14 v=0
      · have := m v ⟨w.1,w.2,z⟩;unfold r;split <;> omega
      unfold r;split <;> omega
    have := positiveFar g u;have := unitLimits g u
    unfold r;split <;> omega
  have w := sum_le_sum (s:=univ) fun v _ => b v
  rw [sum_add_distrib,← mul_sum,pairSum g,pairSum g,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at w
  change _ ≤ 2*(∑ v, h v)+r*(2*S x) at w
  have := (scoreFloor g).1;unfold r at w;split at w <;> omega

noncomputable def cleanRows (x : Code 54) : Finset I := by classical exact univ.filter (leanRoot x)
lemma rootCount (g : Good x) : 22 ≤ (cleanRows x).card := by
  classical
  have t := rootPrice g (fun v => if leanRoot x v then 4 else 0) (by intro v;split <;> decide)
    (by intro v h;rw [ite_eq_left h])
  rw [← sum_filter,sum_const,nsmul_eq_mul] at t
  change 88 ≤ ((cleanRows x).card:ℤ)*4 at t;omega

lemma edgeCell (g : Good x) (a b : J) (u v : ℤ) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1)
    (r : s x a= -2*u) (t0 : s x b= -2*v) (z : t x a b= -2*u*v) :
    ∃ i, leanRoot x i ∧ u*X x i a+v*X x i b≠ -2 := by
  by_contra! bad
  let h (i : I) := (1-u*X x i a)*(1-v*X x i b)
  have h0 (i : I) : u*X x i a=1 ∨ u*X x i a= -1 := by
    rcases hu with l|l <;> rcases Xpm x i a with m|m <;> rw [l,m] <;> decide
  have h1 (i : I) : v*X x i b=1 ∨ v*X x i b= -1 := by
    rcases hv with l|l <;> rcases Xpm x i b with m|m <;> rw [l,m] <;> decide
  have lo (i : I) : 0 ≤ h i := by unfold h;exact mul_nonneg (by have := h0 i;omega) (by have := h1 i;omega)
  have hit (i : I) (p : leanRoot x i) : 4 ≤ h i := by
    have := h0 i;have := h1 i;have := bad i p;unfold h
    rw [show u*X x i a= -1 by omega,show v*X x i b= -1 by omega];decide
  have val (i : I) : h i=1-u*X x i a-v*X x i b+u*v*(X x i a*X x i b) := by unfold h;ring
  have w := rootPrice g h lo hit
  simp only [val,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at w
  unfold s at r t0;unfold t at z;rw [r,t0,z] at w
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num at w

end A25.EvenCase