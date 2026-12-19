import LeapsInBounds.Proofs.A25.Pitch4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def charge (x : Code 54) (r a : J) := 16*(∑ b ∈ quiet x, snag (toneM x) r a b)+due x a
lemma chargePos (x : Code 54) (r a : J) : 0 ≤ charge x r a ∧ charge x r a%16=0 := by
  have p : 0 ≤ ∑ b ∈ quiet x, snag (toneM x) r a b := sum_nonneg fun b _ => by have := snag01 (toneM x) r a b;omega
  have h : 0 ≤ due x a := sum_nonneg fun b _ => by unfold tax; positivity
  have z : (16:ℤ) ∣ due x a := by
    apply dvd_sum; intro b _
    have y := liftMod x a b; unfold tax clip; unfold withinCol at *
    rcases le_total 0 (liftR x a b) with v|v <;> split_ifs <;>
      first | (rw [abs_of_nonneg (by omega)];omega) | (rw [abs_of_nonpos (by omega)];omega)
  unfold charge; omega
lemma toneRev (x : Code 54) (a b : J) : toneM x a b=toneM x b a := by unfold toneM; rw [clipRev]
lemma toneDiag (x : Code 54) (a : J) : toneM x a a=1 := by norm_num [toneM,clipDiag]
lemma fitPitch (x : Code 54) (a0 : A x=36) (k : parityCount x=9) (i : I) (r : J) (hr : r ∈ quiet x)
    (a : J) (ha : a ∈ quiet x) :
    4*abs (|pulse x i a| - |∑ b, clip x r b*X x i b|) ≤ charge x r a := by
  let t := toneM x r a
  have p : t=1 ∨ t= -1 := tonePM x r hr a ha
  have z (b : J) : 4*|clip x a b*X x i b-t*(clip x r b*X x i b)| =
      if ev x b=0 then 16*snag (toneM x) r a b else 0 := by
    by_cases h : ev x b=0
    · rw [ite_eq_left h,toneDouble,toneDouble]; unfold snag t; rw [toneRev x b r]
      have hb := (quietMem x b).mpr h; unfold t at p
      rcases p with l|l <;> rcases tonePM x a ha b hb with e|e <;> rcases tonePM x r hr b hb with f|f <;>
        rcases Xpm x i b with v|v <;> rw [l,e,f,v] <;> decide
    have u := (quietMem x r).mp hr; have v := (quietMem x a).mp ha
    simp [clip,withinCol,u,v,Ne.symm h,h]
  have y := sum_congr (s₁:=univ) rfl (fun b _ => z b)
  rw [← mul_sum,← sum_filter,← mul_sum] at y
  have l := abs_sum_le_sum_abs (fun b => clip x a b*X x i b-t*(clip x r b*X x i b)) univ
  rw [sum_sub_distrib,← mul_sum] at l
  have u := lowCell x a0 k a; rw [(quietMem x a).mp ha] at u;norm_num at u
  have v := clipError x i a
  have w : due x a=4*∑ b, |liftR x a b-clip x a b| := by simp only [due,tax,mul_sum]
  unfold pulse charge quiet; rw [u,sub_zero,w]
  have eq : |t*(∑ b, clip x r b*X x i b)|=|∑ b, clip x r b*X x i b| := by
    rw [abs_mul]; rcases p with e|e <;> norm_num [e]
  rw [← eq]
  apply (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by decide : (0:ℤ) ≤ 4)).trans
  have h := abs_sub_le (∑ b, liftR x a b*X x i b) (∑ b, clip x a b*X x i b) (t*(∑ b, clip x r b*X x i b))
  linarith only [h,l,v,y]

end A25.EvenCase