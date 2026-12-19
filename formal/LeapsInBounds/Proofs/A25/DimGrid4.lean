import LeapsInBounds.Proofs.A25.BlindFour4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma sumShort (short : ∀ i j, D x i j<20) : S x=3*(270-N x 18)+N x 14 := by
  unfold S;rw [sum_congr rfl (fun i _ => solo x (short i)),sum_add_distrib,← mul_sum,deficitSum4];rfl
lemma dimGrid (g : Good x) (short : ∀ i j, D x i j<20) :
    4*(parityCount x-8)^2+24*((270-N x 18)-parityCount x)+8*N x 14+3*(A x-4*parityCount x) ≤ 28 := by
  have m := (parityGrid g).2.2;unfold missing at m;have e := scoreEq g;norm_num at e
  linarith only [m,e,sumShort short]
lemma dimTight (g : Good x) (short : ∀ i j, D x i j<20) (d : ∀ i, 2 ≤ deg x 18 i) :
    7 ≤ parityCount x ∧ 270-N x 18=parityCount x+1 ∧ N x 14=0 ∧ A x ≤ 36 := by
  have y := dimGrid g short
  have := shortDim g short d
  have := (parity54 g).1;have := countEven x 18 (by decide);have := parityGrid g
  have z : 0 ≤ N x 14 := sum_nonneg fun i _ => deg_nn x 14 i
  have := sq_nonneg (parityCount x-8)
  have t : (parityCount x-8)^2 ≤ 1 := by omega
  have l : 7 ≤ parityCount x ∧ parityCount x ≤ 9 := by constructor <;> nlinarith only [t]
  omega
lemma dimClear (g : Good x) (short : ∀ i j, D x i j<20) (d : ∀ i, 2 ≤ deg x 18 i)
    (e : deg x 18 i=4) (a : J) : blind x i a=0 := by
  obtain ⟨_,_,b,t⟩ := dimTight g short d
  by_contra n;have y : blind x i a=1 := by unfold blind at *;split at n <;> split <;> omega
  have r := blindFour g e y
  have z (v : ℤ) (hv : 20 ≤ v) : deg x v i=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := short i j;split <;> omega
  have h := rowH g i;rw [z 20 (by decide),z 22 (by decide),z 24 (by decide),e,r] at h
  have l : deg x 14 i ≤ N x 14 := single_le_sum (f:=deg x 14) (fun j _ => deg_nn x 14 j) (mem_univ _)
  have := signedUpper4 x i;omega

end A25.EvenCase
