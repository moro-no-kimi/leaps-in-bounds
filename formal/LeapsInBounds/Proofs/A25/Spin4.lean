import LeapsInBounds.Proofs.A25.Aligned4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma spinSquare (x : Code 54) : 0 ≤ ∑ a, ∑ b, ∑ c,
    liftR x a b * s x a * (liftR x b c * s x c) := by
  rw [sum_comm]; apply sum_nonneg; intro b _
  simp_rw [liftRev x _ b]
  rw [← sum_mul_sum]; exact mul_self_nonneg _
lemma spinMass (x : Code 54) (k : (∑ a, ev x a) = 11) :
    (∑ a, ∑ b, ∑ c, 6*ev x b*(liftR x c a*(s x c*s x a))) = 66*(spreadSum x-52*A x) := by
  rw [sum_comm]; simp only [← mul_sum,← sum_mul,k]
  have l : (∑ a, ∑ c, liftR x c a*(s x c*s x a)) = spreadSum x-52*A x := by
    rw [sum_comm]
    have h (a c : J) : liftR x a c*(s x a*s x c) = resid x a c*(s x a*s x c) + if a=c then 2*s x a^2 else 0 := by
      unfold liftR diagU; split
      · subst c; ring
      ring
    simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,resProject,← mul_sum,Nat.cast_ofNat]
    unfold spreadSum A; ring
  rw [l]; ring
lemma same3Sum (x : Code 54) (k : (∑ a, ev x a) = 11) : (∑ a, ∑ b, ∑ c, same3 x a b c) = 4075 := by
  have y : (∑ a, (1-ev x a)) = 14 := by rw [sum_sub_distrib,k]; simp
  simp only [same3,sum_add_distrib,← mul_sum,← sum_mul,y,k]; norm_num

theorem spinTrace (g : Good x) (a0 : A x = 44) (b0 : B x = 584) :
    cyc (resid x) (resid x) (resid x) ≤ 18528+3*spreadSum x := by
  obtain ⟨k,z,l⟩ := endCells g a0 b0
  have v (a : J) : ev x a=0 ∨ ev x a=1 := by unfold ev; omega
  have h (a b c : J) : 22*(liftR x a b*liftR x b c*liftR x c a)+3*(liftR x a b*s x a*(liftR x b c*s x c)) ≤
      176*same3 x a b c+6*ev x b*(liftR x c a*(s x c*s x a)) :=
    spinCell _ _ _ _ _ _ _ _ (v a) (v b) (v c) (z a) (z c) (l a b) (l b c) (l c a)
  have y := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => sum_le_sum (s:=univ) (fun c _ => h a b c)))
  simp only [sum_add_distrib] at y
  rw [spinMass x k] at y
  have z1 : (∑ a, ∑ b, ∑ c, 176*same3 x a b c) = 176*4075 := by simp only [← mul_sum,same3Sum x k]
  have z2 : (∑ a, ∑ b, ∑ c, 22*(liftR x a b*liftR x b c*liftR x c a)) = 22*cyc (liftR x) (liftR x) (liftR x) := by simp only [cyc,mul_sum]
  have z3 : 0 ≤ (∑ a, ∑ b, ∑ c, 3*(liftR x a b*s x a*(liftR x b c*s x c))) := by
    simpa only [mul_sum] using (mul_nonneg (by decide : (0:ℤ) ≤ 3) (spinSquare x))
  rw [z1,z2,a0] at y
  have t := cubeShift (resid x) (resRev x) 2
  have zero : (∑ i, resid x i i) = 0 := by simp [resid,tdiag]
  dsimp only at t; rw [sumResid g,b0,zero,Fintype.card_fin] at t
  change cyc (liftR x) (liftR x) (liftR x) = _ at t
  norm_num at t; linarith only [t,y,z3]

theorem noThirtyTwo (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2)
    (b : N x 14 = 32) : False := by
  obtain ⟨a,h,_⟩ := extremeRegular g d b
  have z := weightedTriangles g d c (by omega)
  have t := cubicIdentity g; have y := spinTrace g a h; omega

end A25.EvenCase
