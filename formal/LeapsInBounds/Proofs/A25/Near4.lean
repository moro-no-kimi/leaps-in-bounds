import LeapsInBounds.Proofs.A25.Cost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma costRow (g : Good x) (l : ℤ) (v : parityCount x ≤ l) (w : 25-parityCount x ≤ l) (a b : J) :
    ∑ c, liftCost x a b c ≤ loss x a b*(4*l+missing x-24) := by
  unfold liftCost
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ a)]
  by_cases y : loss x a b=0
  · rw [y,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (lossSize x a b).1
  have h := (lossSize x a b).2 y; have z := lossRow g b
  have t : ∑ c, withinCol x b c ≤ l := by
    simp only [withinEq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
    unfold parityCount at *; rcases classVal x b with r|r <;> rw [r] <;> omega
  simp_rw [same3Eq,← mul_sum]
  have := classVal x a; have := classVal x b
  rcases (show withinCol x a b = 0 ∨ withinCol x a b = 1 by unfold withinCol; split <;> simp) with e|e <;> rw [e] at h ⊢ <;> omega
lemma rotateThree (F : J → J → J → ℤ) : (∑ a, ∑ b, ∑ c, F b c a) = ∑ a, ∑ b, ∑ c, F a b c := by
  rw [sum_comm]; apply sum_congr rfl; intro b _; rw [sum_comm]
lemma sumSame3 (x : Code 54) : ∑ a, ∑ b, ∑ c, same3 x a b c = parityCount x ^ 3 + (25-parityCount x)^3 := by
  have y : (∑ a, (1-ev x a)) = 25-parityCount x := by rw [sum_sub_distrib]; simp [parityCount]
  simp only [same3,sum_add_distrib,← mul_sum,← sum_mul,y,← show parityCount x = ∑ a, ev x a from rfl]; ring

theorem nearTrace (g : Good x) (q : missing x ≤ 56) (l : ℤ) (v : parityCount x ≤ l) (w : 25-parityCount x ≤ l) :
    8*(cyc (resid x) (resid x) (resid x) + 12*B x + 200) ≤
      64*(parityCount x ^ 3+(25-parityCount x)^3)+6*missing x*(4*l+missing x-24) := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => sum_le_sum (s:=univ)
    (fun c _ => liftCell g q a b c)))
  simp only [sum_add_distrib,← mul_sum,sumSame3] at h
  have t := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => costRow g l v w a b))
  simp only [← sum_mul,lossTotal g] at t
  have r := rotateThree (liftCost x); have s := rotateThree (fun a b c => liftCost x b c a)
  rw [s,r] at h
  have u := cubeShift (resid x) (resRev x) 2
  have zero : (∑ i, resid x i i) = 0 := by simp [resid,tdiag]
  dsimp only at u; rw [sumResid g,zero,Fintype.card_fin] at u
  change cyc (liftR x) (liftR x) (liftR x) = _ at u
  norm_num at u; unfold cyc at *; linarith only [h,t,u]

end A25.EvenCase
