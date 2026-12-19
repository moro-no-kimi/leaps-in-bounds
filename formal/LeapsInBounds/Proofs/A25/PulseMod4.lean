import LeapsInBounds.Proofs.A25.ZeroSites4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def remainder (x : Code 54) (f h : J → ℤ) (a b : J) := liftR x a b-2*(f a*f b+h a*h b)

lemma remainderPair (x : Code 54) (f h : J → ℤ) (i : I)
    (d : ∀ a b, 4 ∣ remainder x f h a b) :
    16 ∣ (∑ a, X x i a*(∑ b, remainder x f h a b*X x i b)) - ∑ a, ∑ b, remainder x f h a b := by
  let R := remainder x f h
  let W := fun a b => R a b*(X x i a-1)
  have symm (a b : J) : R a b=R b a := by unfold R remainder;rw [liftRev];ring
  have w : (∑ a, ∑ b, W b a)=∑ a, ∑ b, W a b := by rw [sum_comm]
  have val (a b : J) : X x i a*(R a b*X x i b)-R a b = R a b*(X x i a-1)*(X x i b-1)+W a b+W b a := by
    unfold W;rw [symm b a];ring
  have m (a b : J) : 16 ∣ R a b*(X x i a-1)*(X x i b-1) := by
    have l : 4 ∣ R a b := d a b
    rcases Xpm x i a with y|y <;> rcases Xpm x i b with z|z <;> rw [y,z] <;> omega
  have v (a b : J) : 8 ∣ W a b := by
    have l : 4 ∣ R a b := d a b
    unfold W;rcases Xpm x i a with y|y <;> rw [y] <;> omega
  have p : 16 ∣ ∑ a, ∑ b, R a b*(X x i a-1)*(X x i b-1) := dvd_sum fun a _ => dvd_sum fun b _ => m a b
  have t : 8 ∣ ∑ a, ∑ b, W a b := dvd_sum fun a _ => dvd_sum fun b _ => v a b
  change 16 ∣ (∑ a, X x i a*(∑ b, R a b*X x i b)) - ∑ a, ∑ b, R a b
  simp only [mul_sum,← sum_sub_distrib,val,sum_add_distrib,w];omega

lemma remainderDot (x : Code 54) (f h : J → ℤ) (i : I) (a : J) :
    (∑ b, liftR x a b*X x i b)=(∑ b, remainder x f h a b*X x i b)+
      2*(f a*ip (X x i) f+h a*ip (X x i) h) := by
  unfold ip remainder;simp only [mul_sum,← sum_add_distrib];apply sum_congr rfl;intro b _;ring
lemma remainderMass (g : Good x) (z : leanRoot x i) (f h : J → ℤ) :
    (∑ a, X x i a*(∑ b, remainder x f h a b*X x i b))+2*((ip (X x i) f)^2+(ip (X x i) h)^2) =
      -22+48*deg x 16 i := by
  rw [← (rootLift g z).1]
  have v (y : J → ℤ) : ip (X x i) y ^2 = ∑ a, X x i a*y a*ip (X x i) y := by rw [← sum_mul,sq];rfl
  rw [v f,v h]
  simp only [remainderDot x f h i,mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro a _;rw [← mul_sum];ring

end A25.EvenCase