import LeapsInBounds.Proofs.A25.BankResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
noncomputable def tollW (x : Code 54) (i : I) : ℤ :=
  if mate x i=i then min (deg x 14 i) 2 else if score x i+score x (mate x i)<4 then 1 else 2
noncomputable def tollG (x : Code 54) (i : I) : ℤ :=
  10*tollW x i*H x i-24*tollW x i^2+4*(tollW x i*gap x i (mate x i)*tollW x (mate x i))+
    4*((2*tollW x i-1)*deg x 14 i)
lemma tollNN (x : Code 54) (i : I) : 0 ≤ tollW x i := by
  unfold tollW;have := deg_nn x 14 i;split_ifs <;> omega
lemma tollUnit (e : D x i j=14) : 1 ≤ tollW x i := by
  have := degHere x i j;rw [e] at this;unfold tollW;split_ifs <;> omega
lemma tollSum (g : Good x) : (∑ i, tollW x i) ≤ S x := by
  have h (i : I) (_ : i ∈ univ) : tollW x i+tollW x (mate x i) ≤ score x i+score x (mate x i) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · rw [r,solo x z,tollW,ite_eq_left r];have := defPos4 g i;omega
    have n : i ≠ mate x i := by intro a;rw [← a,Dself] at e;omega
    unfold tollW;rw [invM g,ite_eq_right n.symm,ite_eq_right n]
    have := (farCharges g e).1;split_ifs <;> omega
  have l := sum_le_sum h;rw [pairSum g,pairSum g] at l;unfold S;linarith only [l]

lemma edgeCharge (g : Good x) (i j : I) :
    (tollW x i*E x 14 i j+E x 14 i j*tollW x j-E x 14 i j)+
      (if j=mate x i then tollW x i*gap x i j*tollW x j else 0) ≤ tollW x i*gap x i j*tollW x j := by
  by_cases h : D x i j=14
  · have m : j≠mate x i := by
      rintro rfl;rcases matchCases x i with ⟨r,_⟩|e
      · rw [r,Dself] at h;omega
      omega
    have n : i≠j := by rintro rfl;rw [Dself] at h;omega
    have t := tollUnit h;have r := tollUnit (show D x j i=14 by rw [Dsymm,h])
    rw [ite_eq_right m,E,ite_eq_left h,gap,ite_eq_right n,h];norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr r)]
  rw [E,ite_eq_right h];split
  · simp
  simpa using mul_nonneg (mul_nonneg (tollNN x i) (gapNN g i j)) (tollNN x j)
lemma edgeCone (g : Good x) :
    (∑ i, (2*tollW x i-1)*deg x 14 i)+(∑ i, tollW x i*gap x i (mate x i)*tollW x (mate x i)) ≤ cone x (tollW x) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => edgeCharge g i j
  have r : (∑ i, ∑ j, E x 14 i j*tollW x j)=∑ j, tollW x j*deg x 14 j := by
    rw [sum_comm];apply sum_congr rfl;intro i _;unfold deg;rw [mul_sum]
    apply sum_congr rfl;intro j _;rw [Esymm,mul_comm]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,r,← mul_sum] at h
  unfold cone; simp only [sub_mul,one_mul,mul_assoc (2:ℤ),sum_sub_distrib,← mul_sum]
  unfold deg at *;linarith only [h]
lemma tollBound (g : Good x) : (∑ i, tollG x i) ≤ S x*(∑ i, tollW x i)+25*A x := by
  let f := tollW x
  have t := edgeCone g
  have j := mul_le_mul_of_nonneg_right (tollSum g) (sum_nonneg (s:=univ) fun i _ => tollNN x i)
  have l : (∑ a, linX x f a*s x a)=∑ i, f i*H x i := by
    simp only [linX,H,sum_mul,mul_sum,mul_assoc];rw [sum_comm]
  have y (a : J) (_ : a ∈ univ) : 10*(linX x f a*s x a) ≤ linX x f a^2+25*s x a^2 := by nlinarith only [sq_nonneg (linX x f a-5*s x a)]
  have h := sum_le_sum y;rw [← mul_sum,l,sum_add_distrib,← mul_sum,linNorm g] at h
  unfold tollG A;unfold f at h
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc (10:ℤ),← mul_sum];linarith only [t,h,j]


end A25.EvenCase