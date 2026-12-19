import LeapsInBounds.Proofs.A25.Thin4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def pulse (x : Code 54) (i : I) (a : J) := (∑ b, liftR x a b*X x i b)-s x a
def loud (x : Code 54) (a : J) (i : I) : ℤ := if ev x a=1 ∧ 24 ≤ |pulse x i a| then 1 else 0
lemma clipError (x : Code 54) (i : I) (a : J) :
    |(∑ b, liftR x a b*X x i b)-(∑ b, clip x a b*X x i b)| ≤ ∑ b, |liftR x a b-clip x a b| := by
  rw [← sum_sub_distrib]; apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro b _; rw [← sub_mul,abs_mul]; rcases Xpm x i b with t|t <;> norm_num [t]
lemma clipRow (g : Good x) (m : missing x=32) (a : J) :
    4*(∑ b, |liftR x a b-clip x a b|) ≤ lossDeg x a := by
  rw [mul_sum]; apply sum_le_sum; intro b _; rw [← clipLoss g m]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold withinCol; split <;> decide
lemma aimFive (g : Good x) (k : parityCount x=9) (a : J) (aa : ev x a=1) (r : ℤ) (sr : r=1 ∨ r= -1)
    (T : Finset I) (h : ∀ i ∈ T, 14 ≤ r*(∑ b, clip x a b*X x i b)) : (T.card:ℤ) ≤ 5 := by
  let n := (T.card:ℤ)
  have u := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at u
  simp only [← mul_sum] at u
  change n*14 ≤ r*∑ b, clip x a b*vec x T b at u
  have q : (∑ b, clip x a b ^ 2) = 36 := by
    simp only [clipSq,aa,sub_self,zero_sub,mul_one,show ∀ t : ℤ, -t+2*t=t by intro t;ring,← mul_sum]
    unfold parityCount at k; omega
  have f (b : J) : 0 ≤ 324*vec x T b^2+49*n^2*clip x a b^2-252*n*r*(clip x a b*vec x T b) := by
    rcases sr with v|v <;> rw [v] <;> nlinarith only [sq_nonneg (18*vec x T b-7*n*clip x a b),sq_nonneg (18*vec x T b+7*n*clip x a b)]
  have v := sum_nonneg (s:=univ) (fun b _ => f b)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,q] at v
  have nn : 0 ≤ n := by unfold n; positivity
  have w := vecBound g T; change _ ≤ n^2+24*n at w
  change n ≤ 5; by_contra! bad
  nlinarith only [mul_le_mul_of_nonneg_left u nn,v,w,mul_nonneg nn (show 0 ≤ n-6 by omega),bad]
def tax (x : Code 54) (a b : J) := 4*|liftR x a b-clip x a b|
def due (x : Code 54) (a : J) := ∑ b, tax x a b
lemma dueCap (g : Good x) (m : missing x=32) (a : J) : due x a ≤ 32 := by
  unfold due tax; rw [← mul_sum]; exact (clipRow g m a).trans ((lossRow g a).trans m.le)
lemma taxBudget (g : Good x) (m : missing x=32) (e : ℤ) : (∑ a, if ev x a=e then due x a else 0) ≤ 32 := by
  have y (a b : J) : (if ev x a=e then tax x a b else 0)+(if ev x b=e then tax x b a else 0) ≤ loss x a b := by
    unfold tax; rw [clipRev x b a,liftRev x b a,← clipLoss g m]; unfold withinCol
    split_ifs <;> have := abs_nonneg (liftR x a b-clip x a b) <;> omega
  have p := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => y a b))
  simp only [sum_add_distrib,lossTotal g,m] at p
  rw [sum_comm (f:=fun a b => if ev x b=e then tax x b a else 0)] at p
  simp only [← ite_sum_zero] at p; unfold due; omega
lemma loudCap (g : Good x) (m : missing x=32) (a0 : A x=36) (k : parityCount x=9) (a : J) :
    16*(∑ i, loud x a i) ≤ 5*(if ev x a=1 then due x a else 0) := by
  rcases classVal x a with u|u
  · simp [loud,u]
  rw [u,ite_eq_left rfl]
  have bnd (i : I) : |∑ b, clip x a b*X x i b| ≤ 18 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h (b : J) : |clip x a b*X x i b| = 2*ev x b := by
      rw [abs_mul,clipAbs]; unfold withinCol; rw [u]; rcases classVal x b with v|v <;> rcases Xpm x i b with f|f <;> rw [v,f] <;> decide
    simp only [h,← mul_sum]; unfold parityCount at k; omega
  have sa : s x a=2 ∨ s x a= -2 := by
    have l := lowCell x a0 k a; rw [u] at l
    rcases le_total 0 (s x a) with j|j
    · left; nlinarith
    right; nlinarith
  let P := univ.filter (fun i => 24 ≤ pulse x i a)
  let M := univ.filter (fun i => pulse x i a ≤ -24)
  have eq : ∑ i, loud x a i = (P.card:ℤ)+M.card := by
    unfold P M; rw [← sum_boole,← sum_boole,← sum_add_distrib]; apply sum_congr rfl; intro i _
    unfold loud; rw [u,abs_eq_max_neg]; split_ifs <;> omega
  rw [eq]
  have t : due x a ≤ 32 := dueCap g m a
  have l : 4*(∑ b, |liftR x a b-clip x a b|) = due x a := by simp only [due,tax,mul_sum]
  have y := clipError x
  have ff (i : I) := abs_le.mp (y i a)
  have p := aimFive g k a u 1 (.inl rfl) P (by
    intro i hi; have h := (mem_filter.mp hi).2; unfold pulse at h; have := ff i; omega)
  have z := aimFive g k a u (-1) (.inr rfl) M (by
    intro i hi; have h := (mem_filter.mp hi).2; unfold pulse at h; have := ff i; omega)
  have pp : 0 < (P.card:ℤ) → 4*(24+s x a-18) ≤ due x a := by
    intro hp; obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    have h := (mem_filter.mp hi).2; unfold pulse at h; have := ff i; have := abs_le.mp (bnd i); omega
  have zz : 0 < (M.card:ℤ) → 4*(24-s x a-18) ≤ due x a := by
    intro hp; obtain ⟨i,hi⟩ := card_pos.mp (show 0 < M.card by omega)
    have h := (mem_filter.mp hi).2; unfold pulse at h; have := ff i; have := abs_le.mp (bnd i); omega
  have : 0 ≤ due x a := sum_nonneg fun v _ => by unfold tax; positivity
  omega

lemma fewLoud (g : Good x) (m : missing x=32) (a0 : A x=36) (k : parityCount x=9) :
    (∑ i, ∑ a, loud x a i) ≤ 10 := by
  have q := sum_le_sum (s:=univ) (fun a _ => loudCap g m a0 k a)
  rw [← mul_sum,← mul_sum,sum_comm] at q; have := taxBudget g m 1; omega

end A25.EvenCase