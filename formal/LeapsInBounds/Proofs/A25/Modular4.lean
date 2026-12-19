import LeapsInBounds.Proofs.A25.Variance4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54}

def block (x : Code 54) (r : ℤ) (a b : J) := r*resid x a b + s x a*s x b
def spreadSum (x : Code 54) := ∑ i, H x i ^ 2
lemma blockSum (g : Good x) (r : ℤ) :
    ∑ a, ∑ b, block x r a b ^ 2 = 2*r^2*B x + 2*r*(spreadSum x - 54*A x) + A x ^ 2 := by
  have e (a b : J) : block x r a b ^ 2 = r^2*resid x a b ^ 2 +
      2*r*(resid x a b * (s x a*s x b)) + s x a ^ 2 * s x b ^ 2 := by unfold block; ring
  simp only [e,sum_add_distrib,← mul_sum,sumResid g,resProject,Nat.cast_ofNat]
  have h : ∑ a, s x a ^ 2 = A x := rfl
  rw [h,← sum_mul,h]; unfold spreadSum; ring
lemma diagBlock (x : Code 54) (r : ℤ) (a : J) : 4*s x a ^ 2 ≤ block x r a a ^ 2 := by
  simp only [block,resid,tdiag,ite_true,sub_self,mul_zero,zero_add]
  have d : s x a ≤ -2 ∨ s x a = 0 ∨ 2 ≤ s x a := by rw [s_eq]; omega
  rcases d with d|d|d
  · nlinarith only [mul_nonneg (sq_nonneg (s x a)) (show 0 ≤ s x a^2-4 by nlinarith)]
  · rw [d]; decide
  · nlinarith only [mul_nonneg (sq_nonneg (s x a)) (show 0 ≤ s x a^2-4 by nlinarith)]
lemma parityBlock (x : Code 54) (r : ℤ) (hr : r=1 ∨ r=3) (a b : J) :
    4*(1-ev x a-ev x b+2*ev x a*ev x b)+(if a=b then 4*s x a ^ 2 - 4 else 0) ≤ block x r a b ^ 2 := by
  by_cases h : a=b
  · subst b; have t := diagBlock x r a
    rcases Int.emod_two_eq_zero_or_one (ones x a) with q|q <;> norm_num [ev,q] <;> omega
  have q : s x a * s x b % 4 = 0 := by
    rw [s_eq,s_eq]; norm_num
    rw [show (54-2*ones x a)*(54-2*ones x b) = 4*((27-ones x a)*(27-ones x b)) by ring]; omega
  have sq (f : ones x a % 2 = ones x b % 2) : 4 ≤ block x r a b ^ 2 := by
    apply sq_ge_four_of_two_mod_four
    simp only [block,resid,ite_eq_right h,sub_zero,t_eq]; rcases hr with rfl|rfl <;> omega
  rcases Int.emod_two_eq_zero_or_one (ones x a) with u|u <;>
    rcases Int.emod_two_eq_zero_or_one (ones x b) with v|v <;>
    norm_num [ev,h,u,v] <;> first | exact sq (by omega) | exact sq_nonneg _
lemma doubleBlock (x : Code 54) (a b : J) :
    20*(1-ev x a-ev x b+ev x a*ev x b)+4*ev x a*ev x b +
    (if a=b then 4*s x a ^ 2 - 20 + 16*ev x a else 0) ≤ block x 2 a b ^ 2 + resid x a b ^ 2 := by
  by_cases h : a=b
  · subst b; have t := diagBlock x 2 a; have y := sq_nonneg (resid x a a)
    rcases Int.emod_two_eq_zero_or_one (ones x a) with q|q <;> norm_num [ev,q] <;> omega
  have t0 := sq_nonneg (block x 2 a b); have y := sq_nonneg (resid x a b)
  have l := small_pair54 x a b
  rw [show resid x a b = t x a b from by simp [resid,h]] at y ⊢
  rcases Int.emod_two_eq_zero_or_one (ones x a) with u|u <;>
    rcases Int.emod_two_eq_zero_or_one (ones x b) with v|v <;> norm_num [ev,h,u,v] at l ⊢
  · omega
  · omega
  · omega
  have q : s x a*s x b % 8 = 0 := by
    have aa : s x a % 4 = 0 := by rw [s_eq]; omega
    have bb : s x b % 4 = 0 := by rw [s_eq]; omega
    rw [show s x a = 4*(s x a / 4) by omega,show s x b = 4*(s x b / 4) by omega]
    rw [show 4*(s x a / 4)*(4*(s x b / 4)) = 16*((s x a / 4)*(s x b / 4)) by ring]; omega
  have p : block x 2 a b % 8 = 4 := by simp only [block,resid,ite_eq_right h,sub_zero,t_eq]; omega
  have k : block x 2 a b ≤ -4 ∨ 4 ≤ block x 2 a b := by omega
  rcases k with k|k <;> nlinarith

lemma oddSpread (g : Good x) (r : ℤ) (hr : r=1 ∨ r=3) :
    1152 + 4*A x ≤ 2*r^2*B x + 2*r*(spreadSum x - 54*A x) + A x ^ 2 := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => parityBlock x r hr a b))
  rw [blockSum g] at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  let k := ∑ a, ev x a
  have y : 0 ≤ (k-12)*(k-13) := by
    rcases (show k ≤ 12 ∨ 13 ≤ k by omega) with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  unfold k at y; unfold A at h ⊢; nlinarith only [h,y]
lemma evenSpread (g : Good x) :
    1914 + 4*A x ≤ 10*B x + 4*(spreadSum x - 54*A x) + A x ^ 2 := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => doubleBlock x a b))
  simp only [sum_add_distrib,blockSum g,sumResid g] at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold A at h ⊢; nlinarith only [h,sq_nonneg (2*(∑ a, ev x a)-41)]
end A25.EvenCase