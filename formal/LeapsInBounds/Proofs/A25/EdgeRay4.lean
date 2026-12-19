import LeapsInBounds.Proofs.A25.EdgeMass4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {K L R Z : ℤ}
lemma rayBound (g : Good x) (r : ℤ) :
    (∑ i, tollG x i) ≤ funds x^2+r^2*A x+(10-2*r)*raised x := by
  let f := tollW x
  have t := edgeCone g
  have l : (∑ a, linX x f a*s x a)=∑ i, f i*H x i := by
    simp only [linX,H,sum_mul,mul_sum,mul_assoc];rw [sum_comm]
  have y (a : J) (_ : a ∈ univ) : 2*r*(linX x f a*s x a) ≤ linX x f a^2+r^2*s x a^2 := by nlinarith only [sq_nonneg (linX x f a-r*s x a)]
  have h := sum_le_sum y;rw [← mul_sum,l,sum_add_distrib,← mul_sum,linNorm g] at h
  unfold tollG A raised funds;unfold f at h
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc (10:ℤ),← mul_sum];linarith only [t,h]

theorem rayPressure (g : Good x) (p : TariffPlan (parityCount x) L R Z) (r : ℤ) :
    (896-4*r^2)*parityCount x+R*(270-N x 18)+funds x*(L-funds x) ≤
      (28*parityCount x+76+L)*S x+Z*N x 22+(10-2*r)*raised x := by
  have h := sum_le_sum (s:=univ) fun i _ => edgePrices g p i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,deficitSum4] at h
  have t := sum_le_sum (s:=univ) fun a _ => tariffSite g a
  rw [← mul_sum,sum_comm] at t;change 32*parityCount x ≤ ∑ i, fares x i at t
  change 28*(2*∑ i, fares x i)+R*(2*(270-N x 18))+L*(2*∑ i, tollW x i) ≤
    (28*parityCount x+76+L)*(2*S x)+2*(∑ i, tollG x i)+Z*(2*N x 22) at h
  change 28*(2*∑ i, fares x i)+R*(2*(270-N x 18))+L*(2*funds x) ≤ _ at h
  linarith only [h,t,rayBound g r,congrArg (fun z => r^2*z) (flatGrid g)]

end A25.EvenCase
