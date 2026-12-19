import LeapsInBounds.Proofs.A25.Peaks4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def tilt (x : Code 54) := ∑ i, deg x 16 i*(2-deg x 16 i)
lemma mixNonneg (x : Code 54) (c : ∀ i, deg x 16 i ≤ 2) : 0 ≤ tilt x ∧ 0 ≤ mixB x ∧
    ∀ i, deg x 14 i*(2-deg x 16 i) ≤ mixB x := by
  have l (i : I) (_ : i ∈ univ) := mul_nonneg (deg_nn x 14 i) (sub_nonneg.mpr (c i))
  exact ⟨sum_nonneg (fun i _ => mul_nonneg (deg_nn x 16 i) (sub_nonneg.mpr (c i))),sum_nonneg l,
    fun i => single_le_sum l (mem_univ i)⟩
lemma mixSpread (g : Good x) (d : N x 18 = 270) :
    spreadSum x - 20*A x + 1944 = 16*bSquare x+64*N x 14-64*mixB x-64*tilt x := by
  have z (i : I) : H x i^2-20*H x i+36 = 16*deg x 14 i^2+64*deg x 14 i -
      64*(deg x 14 i*(2-deg x 16 i))-64*(deg x 16 i*(2-deg x 16 i)) := by rw [(regular54 g d i).2.2.2];ring
  have y := sum_congr (s₁:=univ) rfl (fun i _ => z i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,massH,card_univ,Fintype.card_fin,Nat.cast_ofNat] at y
  unfold spreadSum bSquare N mixB tilt; exact y
lemma highSpread (g : Good x) (h : A x ≤ 44) :
    124*A x + 4800 - A x^2 ≤ 4*(spreadSum x + B x) := by
  have l := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => parityBlock x 1 (.inl rfl) a b))
  rw [blockSum g] at l
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at l
  have z := (parityGrid g).1
  have p := mul_nonneg (show 0 ≤ A x-4*parityCount x by omega) (show 0 ≤ 100-A x-4*parityCount x by omega)
  unfold parityCount at *; unfold A at *; nlinarith only [l,p]
lemma mixCap (g : Good x) (d : N x 18 = 270) (m : ℤ) (a : A x = 8*m-4) (i : I) :
    deg x 14 i ≤ m+2*(2-deg x 16 i) := by
  have y := signedLower x i; rw [(regular54 g d i).2.2.2] at y; omega
lemma flatCap (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2) (m : ℤ) (h : 0 ≤ m)
    (a : A x = 8*m-4) (z : mixB x = 0) (i : I) : deg x 14 i ≤ m := by
  have l := (mixNonneg x c).2.2 i; have y := mixCap g d m a i
  by_cases t : deg x 16 i=2
  · omega
  by_contra! bad
  have := mul_pos (show 0 < deg x 14 i by omega) (show 0 < 2-deg x 16 i by have := c i; omega); omega
lemma price28 (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2) (a : A x = 28) :
    108-N x 16 ≤ mixB x + tilt x := by
  have z (i : I) : 2-deg x 16 i ≤ deg x 14 i*(2-deg x 16 i)+deg x 16 i*(2-deg x 16 i) := by
    have h (j : J) : 2*(X x i j*s x j) ≤ s x j ^ 2 := by
      have l : s x j ≤ -2 ∨ s x j = 0 ∨ 2 ≤ s x j := by rw [s_eq]; omega
      rcases Xpm x i j with y|y <;> rw [y] <;> rcases l with p|p|p <;> nlinarith only [p]
    have y : 2*H x i ≤ A x := by simpa only [H,A,← mul_sum] using sum_le_sum (s:=univ) (fun j _ => h j)
    rw [(regular54 g d i).2.2.2] at y; have := deg_nn x 14 i; have := deg_nn x 16 i; have := c i
    nlinarith only [mul_nonneg (show 0 ≤ deg x 14 i+deg x 16 i-1 by omega) (show 0 ≤ 2-deg x 16 i by omega)]
  have y := sum_le_sum (s:=univ) (fun i _ => z i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib] at y; exact y

end A25.EvenCase
