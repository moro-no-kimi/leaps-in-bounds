import LeapsInBounds.Proofs.A25.Cycle4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma tRev (x : Code 54) (a b : J) : t x a b = t x b a := by simp only [t,mul_comm]
lemma gramCube (x : Code 54) : cyc (dot x) (dot x) (dot x) = cyc (t x) (t x) (t x) := by
  have z : cyc (dot x) (dot x) (dot x) = ∑ i, ∑ j, dot x i j * G2 x i j := by
    simp only [cyc,G2,mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _; rw [dotRev x k i]; ring
  have y (a b : J) : (∑ i, ∑ j, dot x i j * (X x i a * X x j b)) = ∑ c, t x b c*t x c a := by
    have swap (i : I) : (∑ j, ∑ c, X x i c*X x j c*(X x i a*X x j b)) =
        ∑ c, ∑ j, X x i c*X x j c*(X x i a*X x j b) := sum_comm
    simp only [dot,sum_mul,swap]; rw [sum_comm]; apply sum_congr rfl; intro c _
    rw [mul_comm (t x b c),t,t,sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  have swap {α β : Type} [Fintype α] [Fintype β] (F : α → α → β → β → ℤ) :
      (∑ i, ∑ j, ∑ a, ∑ b, F i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
    simp_rw [show ∀ i, (∑ j, ∑ a, ∑ b, F i j a b) = ∑ a, ∑ b, ∑ j, F i j a b from
      fun i => by rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]]
    rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]
  rw [z]; simp_rw [← gramFlip,mul_sum]; rw [swap (fun i j a b => dot x i j * (t x a b * (X x i a * X x j b)))]
  unfold cyc; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  have h := congrArg (fun v => t x a b * v) (y a b)
  simp only [mul_sum] at h
  simp_rw [mul_assoc (t x a b)]; rw [← h]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

def unitMat (_ _ : I) : ℤ := 1
lemma massCube (x : Code 54) : cyc unitMat (dot x) (dot x) = spreadSum x := by
  unfold cyc unitMat spreadSum
  have y (i : I) : (∑ j, ∑ k, 1 * dot x j k * dot x k i) = ∑ k, ∑ j, 1 * dot x j k * dot x k i := sum_comm
  simp_rw [y]; rw [sum_comm]; apply sum_congr rfl; intro k _
  have h : ∑ j, dot x j k = H x k := by simp_rw [dotRev x _ k]; exact sumDot x k
  simp only [one_mul,← sum_mul,h,← mul_sum,sumDot,sq]
lemma massTwice (x : Code 54) : cyc unitMat unitMat (dot x) = 54*A x := by
  unfold cyc unitMat; rw [sum_comm]; simp only [one_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have z : (∑ i, ∑ k, dot x k i) = A x := by rw [sum_comm]; simp only [sumDot,massH]
  rw [z]; simp

end A25.EvenCase
