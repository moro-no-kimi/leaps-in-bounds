import LeapsInBounds.Proofs.A25.Fit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma levelEight (g : Good x) (d : N x 18=270) (s : sparse x) (i j k : I) (ne : j ≠ k) (b : deg x 14 i=0)
    (c : shell x i 16={j,k}) (v : D x j k=12) (r : J) (hr : r ∈ quiet x)
    (thin : (∑ a ∈ quiet x, ∑ b ∈ quiet x, snag (toneM x) r a b) ≤ 7) :
    |∑ a, clip x r a*X x i a|=8 := by
  obtain ⟨a0,k0,_,_,_,m⟩ := solePair g d s
  have sz := quietSize x k0
  have t : (∑ a ∈ quiet x, charge x r a) ≤ 144 := by
    have p := taxBudget g m 0; rw [← sum_filter] at p
    simp only [charge,sum_add_distrib,← mul_sum]; unfold quiet at *; omega
  let p := |∑ a, clip x r a*X x i a|
  have fit (a : J) (ha : a ∈ quiet x) : 4*abs (|pulse x i a|-p) ≤ charge x r a := fitPitch x a0 k0 i r hr a ha
  obtain ⟨u,hu,q⟩ : ∃ u ∈ quiet x, |pulse x i u|=p := by
    by_contra! bad
    have l (a : J) (ha : a ∈ quiet x) : 16 ≤ charge x r a := by
      have e := fit a ha; have := chargePos x r a; have w := abs_pos.mpr (sub_ne_zero.mpr (bad a ha));omega
    have := sum_le_sum l; rw [sum_const,nsmul_eq_mul,sz] at this;omega
  obtain ⟨y,z,h⟩ := pitchCount g d i j k ne b c v
  by_contra bad; change p ≠ 8 at bad
  have vals := (h u).1; rw [q] at vals
  by_cases lp : p=0 ∨ p=16
  · have l (a : J) (ha : a ∈ quiet x) : 32 ≤ charge x r a+32*flatPitch x i a := by
      have e := fit a ha; rw [abs_eq_max_neg] at e; have := h a
      have f : 0 ≤ flatPitch x i a := by unfold flatPitch;split <;> decide
      have := chargePos x r a; omega
    have w := sum_le_sum l; rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz] at w
    have := sum_le_sum_of_subset_of_nonneg (f:=flatPitch x i) (subset_univ (quiet x)) (fun a _ _ => by unfold flatPitch;split <;> decide); omega
  have l (a : J) (ha : a ∈ quiet x) : 32 ≤ charge x r a+32*highPitch x i a := by
    have e := fit a ha; rw [abs_eq_max_neg] at e; have := (h a).1
    have := chargePos x r a; unfold highPitch; split <;> omega
  have w := sum_le_sum l; rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz] at w
  have := sum_le_sum_of_subset_of_nonneg (f:=highPitch x i) (subset_univ (quiet x)) (fun a _ _ => by unfold highPitch;split <;> decide); omega


end A25.EvenCase
