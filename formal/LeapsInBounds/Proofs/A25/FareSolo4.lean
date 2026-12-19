import LeapsInBounds.Proofs.A25.FareJoint4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma fareSolo (g : Good x) (z : ∀ j, D x i j<20) :
    fares x i ≤ seats x i*(2*deg x 14 i+2*deficit x i)+6*deficit x i := by
  have y (a : J) (_ : a ∈ univ) : pref x i a*tariff x i a ≤ pref x i a*(2*deg x 14 i+2*deficit x i)+6*shade x i a := by
    rw [tariffSolo z,soloFare];have := shadeNN x i a;unfold pref;split <;> omega
  have h := sum_le_sum y;rw [sum_add_distrib,← sum_mul,← mul_sum] at h
  have s := shadeBudget g i;have p : 0 ≤ leaf x i := by unfold leaf;split <;> decide
  exact h.trans (add_le_add le_rfl (by omega))
lemma seatsBound (g : Good x) (i : I) : seats x i ≤ parityCount x ∧
    4*seats x i ≤ 2*parityCount x+18+12*deficit x i-4*deg x 14 i := by
  refine ⟨sum_le_sum fun a _ => (prefEq g i a).2,?_⟩
  rw [seatsEq g,rowH g];norm_num;unfold deficit
  have := deg_nn x 16 i;have := deg_nn x 20 i;have := deg_nn x 22 i;have := deg_nn x 24 i;omega
lemma fareCalc (b d k a c : ℤ) (hb : 0 ≤ b) (hd : 0 ≤ d) (h : a ≤ k)
    (p : 4*a ≤ 2*k+18+12*d-4*b) (q : c ≤ a*(2*b+2*d)+6*d) :
    (k ≤ 9 → 15*c ≤ 80*(3*b+8*d)+8*d) ∧ (k ≤ 11 → 5*c ≤ 30*(3*b+8*d)+d) ∧
    (k ≤ 15 → 3*c ≤ 24*(3*b+8*d)) := by
  have y (v : ℤ) (t : a ≤ v) : c ≤ v*(2*b+2*d)+6*d := q.trans (add_le_add (mul_le_mul_of_nonneg_right t (by omega)) le_rfl)
  by_cases r : b=0 ∧ d=0
  · rw [r.1,r.2] at q ⊢;norm_num at *;omega
  refine ⟨?_,?_,?_⟩
  · intro u;by_cases l : a ≤ 8
    · have := y 8 l;omega
    have := y 9 (by omega);omega
  · intro u;by_cases l : a ≤ 9
    · have := y 9 l;omega
    have := y 11 (by omega);omega
  intro u;by_cases l : a ≤ 11
  · have := y 11 l;omega
  have := y 15 (by omega);omega

end A25.EvenCase