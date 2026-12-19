import LeapsInBounds.Proofs.A25.SignCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54}

lemma swapNbr (g : Good x) (d : N x 18 = 270) (f : I → ℤ) : ∑ i, nbr x f i = 5*∑ i, f i := by
  simp only [nbr,shell,sum_filter]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro i _
  rw [← (regular54 g d i).1,deg,sum_mul]; apply sum_congr rfl; intro j _; rw [Esymm]; simp [E,ite_mul]
lemma regularTotals (g : Good x) (d : N x 18 = 270) :
    S x = N x 14 ∧ A x = 972-8*N x 16-4*N x 14 ∧ B x = 972-3*A x-8*N x 14 := by
  have s : S x = N x 14 := sum_congr rfl (fun i _ => (regular54 g d i).2.2.1)
  have a := sum_congr (s₁:=univ) rfl (fun i _ => (regular54 g d i).2.2.2)
  rw [massH,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at a
  have e := scoreEq g; norm_num at e; refine ⟨s,?_,by omega⟩; unfold N; unfold I at *; omega
/-- A family of affine supports for the squared star sums; no independent choice of row profiles. -/
theorem globalStarCut (g : Good x) (d : N x 18 = 270) (r : ℤ) :
    4*(1944+256*N x 16-160*N x 14 + 2*r*(7*A x + 324) - 54*r^2) ≤ 54*capEnergy x := by
  have l (i : I) : 4*(36+256*deg x 16 i-32*nbr x (score x) i+2*r*(2*H x i+nbr x (H x) i+6)-r^2) ≤ capEnergy x := by
    nlinarith only [regularStarCut g d i,sq_nonneg (2*H x i+nbr x (H x) i+6-r)]
  have h := sum_le_sum (s:=univ) (fun i _ => l i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,swapNbr g d,massH,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  rw [← (regularTotals g d).1]; unfold S N; linarith only [h]

theorem excludeCounts (g : Good x) (d : N x 18 = 270) (b : N x 14 = 20) (c : N x 16 = 104) :
    1736 ≤ spreadSum x := by
  have t := globalStarCut g d 14; unfold capEnergy at t
  obtain ⟨_,z,y⟩ := regularTotals g d; rw [b,c] at z; rw [b,z] at y; rw [b,c,y,z] at t; norm_num at t; omega

lemma highSpreadArith (a b c n v : ℤ) (bn : 15 ≤ n) (bu : n ≤ 18) (cu : c ≤ 108)
    (ea : a=972-8*c-4*n) (eb : b=972-3*a-8*n) (lb : 576 ≤ b)
    (o : 1152+4*a ≤ 2*b+2*(v-54*a)+a^2)
    (t : 4*(1944+256*c-160*n+2*14*(7*a+324)-54*14^2) ≤ 54*(8*b+4*(v-54*a)+a^2)) :
    2305 ≤ v-20*a+1944 ∧ (a ≤ 48 → 1249+64*n ≤ v-20*a+1944) := by
  have m : 36 ≤ a ∧ a ≤ 92 := by omega
  by_cases l : a ≤ 48
  · have h : 1249+64*n ≤ v-20*a+1944 := by
      nlinarith only [o,eb,ea,cu,bn,bu,l,
        mul_nonneg (show 0 ≤ a-36 by omega) (show 0 ≤ 48-a by omega)]
    refine ⟨?_,fun _ => h⟩
    nlinarith only [o,eb,bn,mul_nonneg (show 0 ≤ a-36 by omega) (show 0 ≤ 48-a by omega)]
  refine ⟨?_,by omega⟩
  by_cases u : a ≤ 53
  · nlinarith only [o,eb,bn,mul_nonneg (show 0 ≤ a-48 by omega) (show 0 ≤ 53-a by omega)]
  nlinarith only [t,eb,ea,bn,bu,mul_nonneg (show 0 ≤ a-54 by omega) (show 0 ≤ 92-a by omega)]
end A25.EvenCase