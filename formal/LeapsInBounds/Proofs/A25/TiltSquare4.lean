import LeapsInBounds.Proofs.A25.TiltPrice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 580000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma gainBound (g : Good x) : (∑ i, tiltGain x i) ≤ (∑ i, tiltW x i)^2-52*(∑ i, tiltW x i)+25*A x := by
  let f := tiltW x
  have nn (i : I) : 0 ≤ f i := by unfold f tiltW;split;exact deg_nn _ _ _;decide
  have t : (∑ i, f i*gap x i (mate x i)*f (mate x i)) ≤ cone x f := by
    apply sum_le_sum;intro i _
    exact single_le_sum (f:=fun j => f i*gap x i j*f j) (fun j _ => mul_nonneg (mul_nonneg (nn i) (gapNN g i j)) (nn j)) (mem_univ _)
  have l : (∑ a, linX x f a*s x a)=∑ i, f i*H x i := by
    simp only [linX,H,sum_mul,mul_sum,mul_assoc];rw [sum_comm]
  have y (a : J) (_ : a ∈ univ) : 10*(linX x f a*s x a) ≤ linX x f a^2+25*s x a^2 := by nlinarith only [sq_nonneg (linX x f a-5*s x a)]
  have h := sum_le_sum y;rw [← mul_sum,l,sum_add_distrib,← mul_sum,linNorm g] at h
  unfold tiltGain A;unfold f at t h
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc (10:ℤ),← mul_sum];linarith only [t,h]

theorem no230 (g : Good x) (h : N x 18=230) : False := by
  obtain ⟨k,s,_⟩ := (rate230 g).2 h
  have a := flatGrid g;rw [k] at a
  have y := sum_le_sum (s:=univ) fun i _ => (tiltPay g h i).1
  have z := sum_le_sum (s:=univ) fun i _ => (tiltPay g h i).2.1
  have v := sum_le_sum (s:=univ) fun i _ => (tiltPay g h i).2.2
  rw [pairSum g,pairSum g] at y
  rw [← mul_sum,pairSum g,sum_add_distrib,← mul_sum,pairSum g,pairSum g,deficitSum4] at z
  rw [sum_sub_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,deficitSum4] at v
  unfold S at s
  have m : 22 ≤ ∑ i, tiltW x i := by linarith only [z,s,h]
  have n : (∑ i, tiltW x i) ≤ 30 := by linarith only [y,s]
  have p := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr n)
  linarith only [p,a,gainBound g,v,s,h]

theorem rate232 (g : Good x) : 232 ≤ N x 18 := by
  have := (rate230 g).1;have := countEven x 18 (by decide);have l : N x 18≠230 := no230 g;omega

end A25.EvenCase