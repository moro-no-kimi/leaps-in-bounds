import LeapsInBounds.Proofs.A25.PinIncidence4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {f : I → ℤ}
lemma selectEdge (g : Good x) (z : ∀ i, f i=0 ∨ f i=1) (i j : I) :
    (f i*E x 14 i j+E x 14 i j*f j-E x 14 i j)+
      (if j=mate x i then f i*gap x i j*f j else 0) ≤ f i*gap x i j*f j := by
  by_cases h : D x i j=14
  · have m : j≠mate x i := by
      rintro rfl;rcases matchCases x i with ⟨r,_⟩|e
      · rw [r,Dself] at h;omega
      omega
    have n : i≠j := by rintro rfl;rw [Dself] at h;omega
    have t : f i≤1 := by rcases z i with t|t <;> omega
    have r : f j≤1 := by rcases z j with t|t <;> omega
    rw [ite_eq_right m,E,ite_eq_left h,gap,ite_eq_right n,h];norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr r)]
  rw [E,ite_eq_right h];split
  · simp
  simpa using mul_nonneg (mul_nonneg (show 0≤f i by rcases z i with t|t <;> omega) (gapNN g i j)) (show 0≤f j by rcases z j with t|t <;> omega)
lemma selectCone (g : Good x) (z : ∀ i, f i=0 ∨ f i=1) :
    (∑ i, (2*f i-1)*deg x 14 i)+(∑ i, f i*gap x i (mate x i)*f (mate x i)) ≤ cone x (f) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => selectEdge g z i j
  have r : (∑ i, ∑ j, E x 14 i j*f j)=∑ j, f j*deg x 14 j := by
    rw [sum_comm];apply sum_congr rfl;intro i _;unfold deg;rw [mul_sum]
    apply sum_congr rfl;intro j _;rw [Esymm,mul_comm]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,r,← mul_sum] at h
  unfold cone; simp only [sub_mul,one_mul,mul_assoc (2:ℤ),sum_sub_distrib,← mul_sum]
  unfold deg at *;linarith only [h]
lemma selectSquare (g : Good x) (z : ∀ i, f i=0 ∨ f i=1) :
    2*(∑ i, f i*H x i)+4*(∑ i, (2*f i-1)*deg x 14 i)+4*(∑ i, f i*gap x i (mate x i)*f (mate x i)) +
    (∑ a, (s x a-linX x f a)^2) ≤ (∑ i, f i)^2+24*(∑ i, f i)+A x := by
  have l : (∑ a, linX x f a*s x a)=∑ i, f i*H x i := by
    simp only [linX,H,sum_mul,mul_sum,mul_assoc];rw [sum_comm]
  have y (a : J) : (s x a-linX x f a)^2 = linX x f a^2+s x a^2-2*(linX x f a*s x a) := by ring
  have t (i : I) : f i^2=f i := by rcases z i with h|h <;> simp [h]
  simp only [y,sum_sub_distrib,sum_add_distrib,← mul_sum,l,linNorm g,t]
  unfold A;linarith only [selectCone g z]

end A25.EvenCase
