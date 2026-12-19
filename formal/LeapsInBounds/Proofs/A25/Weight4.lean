import LeapsInBounds.Proofs.A25.Incidence4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j : I}

def wSum (x : Code 54) (f : I → ℤ) (a : J) := ∑ i, f i * X x i a
lemma weightGram (x : Code 54) (f : I → ℤ) :
    (∑ a, wSum x f a ^ 2) = ∑ i, ∑ j, f i*f j*dot x i j := by
  unfold wSum dot; simp only [sq,sum_mul_sum]; simp only [mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro a _; ring
lemma weightL (x : Code 54) (f : I → ℤ) (r : ℤ) :
    0 ≤ r^2*A x + 2*r*(∑ i, f i*H x i) + ∑ i, ∑ j, f i*f j*dot x i j := by
  have z : ∑ a, s x a*wSum x f a = ∑ i, f i*H x i := by
    simp only [H,wSum,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro a _; ring
  have u := sum_nonneg (s:=univ) (fun a _ => show 0 ≤ r^2*s x a ^ 2 + 2*r*(s x a*wSum x f a)+wSum x f a ^ 2 by
    nlinarith only [sq_nonneg (r*s x a+wSum x f a)])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,z,weightGram] at u; exact u
lemma weightEdge (g : Good x) (i j : I) :
    deg x 14 i*deg x 14 j*dot x i j ≤ deg x 14 i*deg x 14 j + (if i=j then 24*deg x 14 i ^ 2 else 0) -
      4*(E x 14 i j*deg x 14 i + E x 14 i j*deg x 14 j - E x 14 i j) := by
  by_cases e : i=j
  · subst j; norm_num [dot_dist,E,Dself]; nlinarith
  rw [ite_eq_right e]; unfold E; split
  · rename_i h
    have a := degHere x i j; have b := degHere x j i; rw [Dsymm x j i,h] at b; rw [h] at a
    rw [dot_dist,h]; nlinarith only [mul_nonneg (show 0 ≤ deg x 14 i-1 by omega) (show 0 ≤ deg x 14 j-1 by omega)]
  simpa using mul_le_mul_of_nonneg_left (dotMax g e) (mul_nonneg (deg_nn x 14 i) (deg_nn x 14 j))
lemma weightUpper (g : Good x) :
    ∑ i, ∑ j, deg x 14 i*deg x 14 j*dot x i j ≤ N x 14 ^ 2 + 16*bSquare x + 4*N x 14 := by
  have p (i : I) : ∑ j, E x 14 i j*deg x 14 i = deg x 14 i ^ 2 := by rw [← sum_mul,sq]; rfl
  have q : (∑ i, ∑ j, E x 14 i j*deg x 14 j) = ∑ j, deg x 14 j ^ 2 := by
    rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← p]; apply sum_congr rfl; intro i _; rw [Esymm]
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => weightEdge g i j))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,q,p] at h
  rw [← sum_mul] at h; unfold bSquare N; unfold deg at *; nlinarith only [h]

theorem degreeProjection (g : Good x) (r : ℤ) :
    0 ≤ r^2*A x + 2*r*(∑ i, deg x 14 i*H x i) + N x 14 ^ 2 + 16*bSquare x + 4*N x 14 := by
  linarith only [weightUpper g,weightL x (deg x 14) r]
end A25.EvenCase