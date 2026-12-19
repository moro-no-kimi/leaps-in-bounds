import LeapsInBounds.Proofs.A25.BigCell4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def lossDeg (x : Code 54) (a : J) := ∑ b, loss x a b
lemma lossEnds (g : Good x) (a b : J) (n : a ≠ b) :
    lossDeg x a + lossDeg x b ≤ missing x + loss x a b := by
  let U : Finset J := {a,b}
  have h (v : J) (_ : v ∈ Uᶜ) : loss x a v + loss x b v ≤ lossDeg x v := by
    have z := sum_le_sum_of_subset_of_nonneg (f:=loss x v) (subset_univ U) (fun j _ _ => (lossSize x v j).1)
    rw [lossSymm x a v,lossSymm x b v]; simpa [U,n,lossDeg] using z
  have u := sum_le_sum h
  have z := sum_add_sum_compl U (fun v => loss x a v+loss x b v)
  have w := sum_add_sum_compl U (lossDeg x)
  have p : ∑ v ∈ U, (loss x a v+loss x b v) = 2*loss x a b := by simp [U,n,lossDiag,lossSymm x b a,two_mul]
  have y : ∑ v ∈ U, lossDeg x v = lossDeg x a + lossDeg x b := by simp [U,n]
  rw [p,sum_add_distrib (s:=univ)] at z; rw [y] at w
  unfold lossDeg at *; rw [lossTotal g] at w; omega
lemma withinLimit (x : Code 54) (l : ℤ) (v : parityCount x ≤ l) (w : 25-parityCount x ≤ l) (b : J) :
    ∑ c, withinCol x b c ≤ l := by
  simp only [withinEq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  unfold parityCount at *; rcases classVal x b with r|r <;> rw [r] <;> omega
lemma costEdge (g : Good x) (l : ℤ) (v : parityCount x ≤ l) (w : 25-parityCount x ≤ l) (a b : J) :
    (∑ c, liftCost x a b c)+(∑ c, liftCost x b a c) ≤ loss x a b*(8*l+missing x-16) := by
  have u : withinCol x b a = withinCol x a b := by unfold withinCol; simp only [eq_comm (a:=ev x a)]
  unfold liftCost
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,same3Eq,u,lossSymm x b a,← mul_add]
  by_cases y : loss x a b=0
  · simp [y]
  apply mul_le_mul_of_nonneg_left _ (lossSize x a b).1
  have h := (lossSize x a b).2 y
  have z := lossEnds g a b (by rintro rfl; exact y (lossDiag x a))
  have t := withinLimit x l v w b; have p := withinLimit x l v w a
  unfold lossDeg at z
  rcases (show withinCol x a b = 0 ∨ withinCol x a b = 1 by unfold withinCol; split <;> simp) with e|e <;> rw [e] at h ⊢ <;> omega
theorem pairTrace (g : Good x) (q : missing x ≤ 64) (l : ℤ) (v : parityCount x ≤ l) (w : 25-parityCount x ≤ l) :
    8*(cyc (resid x) (resid x) (resid x) + 12*B x + 200) ≤
      64*(parityCount x ^ 3+(25-parityCount x)^3)+3*missing x*(8*l+missing x-16) := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => sum_le_sum (s:=univ)
    (fun c _ => liftCell64 g q a b c)))
  simp only [sum_add_distrib,← mul_sum,sumSame3] at h
  have t := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => costEdge g l v w a b))
  simp only [sum_add_distrib,← sum_mul,lossTotal g] at t
  rw [sum_comm (f:=fun b a => ∑ c, liftCost x a b c)] at t
  have r := rotateThree (liftCost x); have s := rotateThree (fun a b c => liftCost x b c a)
  rw [s,r] at h
  have u := cubeShift (resid x) (resRev x) 2
  have zero : (∑ i, resid x i i) = 0 := by simp [resid,tdiag]
  dsimp only at u; rw [sumResid g,zero,Fintype.card_fin] at u
  change cyc (liftR x) (liftR x) (liftR x) = _ at u
  norm_num at u; unfold cyc at *; linarith only [h,t,u]


end A25.EvenCase
