import LeapsInBounds.Proofs.A25.EdgeApply4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {K L R Z : ℤ}
lemma edgePrices (g : Good x) (p : TariffPlan (parityCount x) L R Z) (i : I) :
    let j := mate x i
    28*(fares x i+fares x j)+R*(deficit x i+deficit x j)+L*(tollW x i+tollW x j) ≤
    (28*parityCount x+76+L)*(score x i+score x j)+(tollG x i+tollG x j)+Z*(deg x 22 i+deg x 22 j) := by
  dsimp only
  rcases matchCases x i with ⟨r,z⟩|e
  · rw [r];linarith only [tollSolo g p z r]
  have n : i≠mate x i := by intro a;rw [← a,Dself] at e;omega
  have := lengths g i (mate x i) n;have := noLast g i (mate x i)
  rcases (show D x i (mate x i)=20 ∨ D x i (mate x i)=22 by omega) with a|a
  · exact tollFar20 g p a
  exact tollFar22 g p a

theorem edgePressure (g : Good x) (p : TariffPlan (parityCount x) L R Z) (l : S x ≤ L) :
    796*parityCount x+R*(270-N x 18) ≤ (28*parityCount x+76+L)*S x+Z*N x 22 := by
  have h := sum_le_sum (s:=univ) fun i _ => edgePrices g p i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,deficitSum4] at h
  have t := sum_le_sum (s:=univ) fun a _ => tariffSite g a
  rw [← mul_sum,sum_comm] at t;change 32*parityCount x ≤ ∑ i, fares x i at t
  have z := mul_le_mul_of_nonneg_right l (sum_nonneg (s:=univ) fun i _ => tollNN x i)
  change 28*(2*∑ i, fares x i)+R*(2*(270-N x 18))+L*(2*∑ i, tollW x i) ≤
    (28*parityCount x+76+L)*(2*S x)+2*(∑ i, tollG x i)+Z*(2*N x 22) at h
  linarith only [h,t,z,tollBound g,flatGrid g]

theorem edgeLimits (g : Good x) : 236 ≤ N x 18 ∧
    (N x 18=236 → (parityCount x=9 ∧ S x=30 ∨ parityCount x=11 ∧ S x=32) ∧
      4 ≤ N x 22 ∧ N x 22 ≤ 6 ∧ missing x=0) := by
  have y := activeRange g;have h := budget32 g;have t := tariffPressure g;have b := gridBudget g;have := flatGrid g
  have := countEven x 18 (by decide);have := countEven x 22 (by decide);have := rate232 g
  have := (flatTotals g).1;have nn : 0 ≤ N x 20 := sum_nonneg fun i _ => deg_nn x 20 i
  have y9 (m : parityCount x=9) : 796*9+117*(270-N x 18) ≤ 358*S x+104*N x 22 := by
    rw [m] at h;norm_num at h
    have v := edgePressure g (L:=30) (R:=117) (Z:=104) (by simp [TariffPlan,m]) (by omega)
    rw [m] at v;exact v
  have y11 (m : parityCount x=11) : 796*11+145*(270-N x 18) ≤ 416*S x+103*N x 22 := by
    rw [m] at h;norm_num at h
    have v := edgePressure g (L:=32) (R:=145) (Z:=103) (by simp [TariffPlan,m]) (by omega)
    rw [m] at v;exact v
  have y13 (m : parityCount x=13) : 796*13+111*(270-N x 18) ≤ 470*S x+0*N x 22 := by
    rw [m] at h;norm_num at h
    have v := edgePressure g (L:=30) (R:=111) (Z:=0) (by simp [TariffPlan,m]) (by omega)
    rw [m] at v;exact v
  rcases (show parityCount x=5 ∨ parityCount x=7 ∨ parityCount x=9 ∨ parityCount x=11 ∨ parityCount x=13 ∨ parityCount x=15 by omega) with e|e|e|e|e|e <;> rw [e] at h b <;> norm_num at h b <;> omega

end A25.EvenCase