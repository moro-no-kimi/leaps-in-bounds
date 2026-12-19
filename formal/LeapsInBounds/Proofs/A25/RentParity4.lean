import LeapsInBounds.Proofs.A25.RentPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
def activeSame (x : Code 54) (i j : I) := ∑ a ∈ same x i j, ev x a
lemma activeSameBound (x : Code 54) (i j : I) : activeSame x i j ≤ 25-D x i j := by
  have h := sum_le_sum (s:=same x i j) (fun a _ => show ev x a ≤ 1 by rcases classVal x a with r|r <;> omega)
  rw [sum_const,nsmul_eq_mul,mul_one,same_size] at h;exact h
lemma activeMod (x : Code 54) (i j : I) : 8 ∣ H x i+H x j-4*activeSame x i j := by
  have d : 8 ∣ ∑ a, (X x i a*s x a+X x j a*s x a-4*(if x i a=x j a then ev x a else 0)) := by
    apply dvd_sum;intro a _
    by_cases p : x i a=x j a
    · have l : X x i a=X x j a := by simp [X,p]
      rw [ite_eq_left p,← l];unfold ev;rw [s_eq]
      rcases Xpm x i a with z|z <;> rw [z] <;> norm_num <;> omega
    have l : X x i a= -X x j a := by
      unfold X;cases h : x i a <;> cases k : x j a <;> simp [h,k] at p <;> decide
    rw [ite_eq_right p,l];simp
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter] at d;exact d
lemma iso22H (g : Good x) (e : D x i j=22) : H x i = 58-4*(deg x 14 i+2*deg x 16 i) := by
  have h := farIso g (show 20 ≤ D x i j by omega);have := h.2.1 e.ge
  have := deg_nn x 20 i;have := deg_nn x 24 i;have u := degHere x i j;rw [e] at u
  rw [rowH g];norm_num;omega

lemma activePrice (g : Good x) (e : 20 ≤ D x i j) :
    activeSame x i j*duplex x i j ≤ 4*(waste x i+waste x j) := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have h := isoInfo g e;have t := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e);rw [Dsymm x j i] at t
  have := lengths g i j n;have := noLast g i j;have := deg_nn x 14 i;have := deg_nn x 14 j
  have p := activeMod x i j;have q := activeSameBound x i j
  have r := (levySize g e).1
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · have y := h.1 m;have z := t.1 m;norm_num at y z
    have := fiveTips20 g m;have := (farCharges g e).2.1 m
    by_cases o : activeSame x i j=5
    · have l : deg x 18 i+deg x 18 j=3 → 1 ≤ deg x 14 i+deg x 14 j := by
        intro z1;by_contra! z2
        have z3 : deg x 14 i+deg x 14 j=0 := by omega
        rw [show H x i+H x j-4*activeSame x i j=68-8*(deg x 16 i+deg x 16 j) by omega] at p
        omega
      rw [o];unfold duplex waste deficit;split <;> omega
    apply (mul_le_mul_of_nonneg_right (show activeSame x i j ≤ 4 by omega) r).trans
    unfold duplex waste deficit;split <;> omega
  have := h.2.1 m;have := t.2.1 m;have := fiveMarks g m
  have := iso22H g m;have := iso22H g (show D x j i=22 by rw [Dsymm];exact m)
  by_cases o : activeSame x i j=3
  · rw [o];unfold duplex waste deficit;split <;> omega
  apply (mul_le_mul_of_nonneg_right (show activeSame x i j ≤ 2 by omega) r).trans
  unfold duplex waste deficit;split <;> omega
lemma activeMatched (g : Good x) (e : 20 ≤ D x i (mate x i)) :
    ∑ a, ev x a*levy x i a ≤ 4*jointWaste x i := by
  simp only [levyFar g e,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]
  exact activePrice g e

end A25.EvenCase