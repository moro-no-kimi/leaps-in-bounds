import LeapsInBounds.Proofs.A25.Wind4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u v : ℤ}
lemma windPrice (g : Good x) (h : I → ℤ) (lo : ∀ v, 0 ≤ h v) (m : ∀ v, leanRoot x v → 48 ≤ h v) :
    48*(54-(if S x ≤ 14 then 2*S x else S x)) ≤ ∑ v, h v := by
  let r : ℤ := if S x ≤ 14 then 96 else 48
  have b (v : I) : 96 ≤ h v+h (mate x v)+r*(score x v+score x (mate x v)) := by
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
  have := (scoreFloor g).1;unfold r at w;split at w <;> split <;> omega


/-- A necessary site-pair inequality, with no restriction on sums or column shape. -/
theorem windLimit (g : Good x) (ne : a ≠ b) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1)
    (p : ∀ i, leanRoot x i → windPin x a b u v i) :
    48*(54-(if S x ≤ 14 then 2*S x else S x)) ≤ 20*(54-u*s x a-v*s x b+u*v*t x a b) := by
  have w := windPrice g _ (windFeeNN g a b hu hv) (fun i z => windFeeHigh g ne hu hv (p i z))
  unfold windFee at w;rw [sum_add_distrib,sum_sub_distrib,windFlip x a b u v,sub_self,zero_add,← mul_sum] at w
  have val (i : I) : face x a b (-u) (-v) i=1-u*X x i a-v*X x i b+u*v*(X x i a*X x i b) := by unfold face;ring
  simp only [val,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at w
  unfold s t;norm_num at w;exact w

theorem windEscape (g : Good x) (m : S x ≤ 30) (ne : a ≠ b) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1)
    (r : s x a= -2*u) (t0 : s x b= -2*v) (z : t x a b= -2*u*v) :
    ∃ i, leanRoot x i ∧ ¬ windPin x a b u v i := by
  by_contra! bad
  have w := windLimit g ne hu hv bad
  rw [r,t0,z] at w;rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num at w <;> split at w <;> omega

end A25.EvenCase
