import LeapsInBounds.Proofs.A25.Triangle4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j : I}

def signStar (x : Code 54) (i : I) (a : J) := 2*X x i a + Y x i a
def bil (x : Code 54) (f h : J → ℤ) := ∑ a, ∑ b, block x 2 a b * (f a*h b)
def entry (x : Code 54) (i j : I) := 2*(G2 x i j - 54*dot x i j) + H x i * H x j
lemma entryRev (x : Code 54) (i j : I) : entry x i j = entry x j i := by
  have h : G2 x i j = G2 x j i := by unfold G2; simp only [mul_comm]
  unfold entry; rw [h,dotRev x i j,mul_comm (H x i)]
lemma bilLeft (x : Code 54) (i : I) (f : J → ℤ) :
    bil x (signStar x i) f = 2*bil x (X x i) f + ∑ j ∈ shell x i 18, bil x (X x j) f := by
  have z (a b : J) : block x 2 a b * (signStar x i a * f b) = 2*(block x 2 a b*(X x i a*f b)) +
      ∑ j ∈ shell x i 18, block x 2 a b*(X x j a*f b) := by
    unfold signStar Y vec; rw [← mul_sum,← sum_mul]; ring
  unfold bil; simp only [z,sum_add_distrib,← mul_sum]
  congr 1; rw [sum_comm (s:=shell x i 18)]; apply sum_congr rfl; intro a _; rw [sum_comm]; simp only [mul_sum]
lemma bilRow (x : Code 54) (i j : I) :
    bil x (X x j) (signStar x i) = 2*entry x i j + ∑ k ∈ shell x i 18, entry x j k := by
  have z (a b : J) : block x 2 a b * (X x j a * signStar x i b) = 2*(block x 2 a b*(X x j a * X x i b)) +
      ∑ k ∈ shell x i 18, block x 2 a b*(X x j a*X x k b) := by
    unfold signStar Y vec; rw [← mul_sum,← mul_sum]; ring
  unfold bil; simp only [z,sum_add_distrib,← mul_sum,blockEntry]
  rw [entryRev x i j]; unfold entry; congr 1
  have t : (∑ a, ∑ b, ∑ k ∈ shell x i 18, block x 2 a b * (X x j a * X x k b)) =
      ∑ k ∈ shell x i 18, ∑ a, ∑ b, block x 2 a b * (X x j a * X x k b) := by
    rw [sum_comm (s:=shell x i 18)]; apply sum_congr rfl; intro a _; rw [sum_comm]
  simp only [mul_sum]; rw [t]; simp only [blockEntry]
lemma bilStar (x : Code 54) (i : I) :
    bil x (signStar x i) (signStar x i) = 4*entry x i i + 4*(∑ j ∈ shell x i 18, entry x i j) +
    ∑ j ∈ shell x i 18, ∑ k ∈ shell x i 18, entry x j k := by
  rw [bilLeft]; simp only [bilRow,sum_add_distrib,← mul_sum]; ring
lemma bilCap (g : Good x) (p : deg x 18 i = 5) :
    4*bil x (signStar x i) (signStar x i) ≤ capEnergy x := by
  have s (a : J) : signStar x i a = 1 ∨ signStar x i a = -1 := by
    unfold signStar; have := sat18 g p a; have := Xpm x i a; omega
  have c (a b : J) : 4*(block x 2 a b*(signStar x i a*signStar x i b)) ≤ block x 2 a b ^ 2 := by
    have h := blockFour x a b
    have e : block x 2 a b ≤ -4 ∨ block x 2 a b = 0 ∨ 4 ≤ block x 2 a b := by omega
    rcases s a with u|u <;> rcases s b with v|v <;> rw [u,v] <;> rcases e with w|w|w <;> nlinarith only [w]
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => c a b))
  simp only [← mul_sum,blockSum g] at h
  unfold capEnergy bil; linarith only [h]
lemma edgeLow (g : Good x) (e : D x i j = 18) :
    2*(-36+H x i+H x j)+H x i*H x j ≤ entry x i j := by
  have l (v : I) : dot x i v + dot x j v - 1 - (if v=i then 288 else 0) - (if v=j then 288 else 0) ≤
      dot x i v * dot x j v := by
    by_cases h : v=i
    · subst v; rw [dotRev x j i,dot_dist,dot_dist,Dself,e,ite_eq_left rfl]; split_ifs <;> decide
    by_cases z : v=j
    · subst v; rw [dot_dist,dot_dist,Dself,e,ite_eq_left rfl,ite_eq_right h]; decide
    simp only [h,z,ite_false,sub_zero]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (dotMax g (Ne.symm h)))
      (sub_nonpos.mpr (dotMax g (Ne.symm z)))]
  have r := sum_le_sum (s:=univ) (fun v _ => l v)
  simp only [sum_add_distrib,sum_sub_distrib,sumDot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,mul_one] at r
  unfold I at *; unfold entry G2; rw [dot_dist,e]; omega
end A25.EvenCase