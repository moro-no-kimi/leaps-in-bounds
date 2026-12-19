import LeapsInBounds.Proofs.A25.Combined4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v : Fin m} {a : J}

def pivot (x : Code m) (i j k : Fin m) (a : J) := 3*X x i a+X x j a+X x k a+Y x i a
lemma pivotNorm (g : Good x) (p : deg x 18 i = 5) (e : D x i j = 16) (f : D x i k = 16)
    (h : D x j k = 16) : ∑ a, pivot x i j k a ^ 2 ≤ 12 := by
  have l := offShell g p (show D x i j ≠ 18 by omega)
  have r := offShell g p (show D x i k ≠ 18 by omega)
  have b : ∑ a, Y x i a ^ 2 ≤ 145 := by
    have t := vecBound g (shell x i 18); rw [shell_card,p] at t; exact t
  have z : ip (X x i) (Y x i) = -55 := by
    rw [ipShell,sum_congr rfl (show ∀ u ∈ shell x i 18, dot x i u = -11 from
      fun u hu => by rw [dot_dist,(mem_filter.mp hu).2]; decide),sum_const,nsmul_eq_mul,shell_card,p]; decide
  have w (a : J) : pivot x i j k a ^ 2 = 11+6*(X x i a*X x j a)+6*(X x i a*X x k a)+
      2*(X x j a*X x k a)+6*(X x i a*Y x i a)+2*(X x j a*Y x i a)+2*(X x k a*Y x i a)+Y x i a ^ 2 := by
    unfold pivot; nlinarith only [Xsq x i a,Xsq x j a,Xsq x k a]
  have u := ipLine x i j; have t := ipLine x i k; have y := ipLine x j k
  unfold ip at *
  simp only [w,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]; omega
lemma fourOpposite (g : Good x) (p : deg x 18 i = 5) (e : D x i j = 16) (f : D x i k = 16)
    (h : D x j k = 16) (b : X x j a = X x i a) (c : X x k a = X x i a) :
    Y x i a = -3*X x i a := by
  have z := (single_le_sum (s:=univ) (f:=fun r => pivot x i j k r ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans (pivotNorm g p e f h)
  unfold pivot at z; rw [b,c] at z
  rcases sat18 g p a with l|l
  · rw [l] at z; nlinarith only [z,Xsq x i a]
  exact l

def delta (x : Code m) (i v : Fin m) := D x i v-12
def toll (x : Code m) (i v : Fin m) := ∑ t ∈ shell x i 18, delta x t v
lemma pivotToll (g : Good x) (p : deg x 18 i = 5) (e : D x i j = 16) (f : D x i k = 16)
    (h : D x j k = 16) (v : Fin m) :
    2 ≤ 3*delta x i v+delta x j v+delta x k v+toll x i v := by
  have l (a : J) : 2*(X x v a*pivot x i j k a) ≤ pivot x i j k a ^ 2 := by
    have w : 1 ≤ (X x v a - pivot x i j k a)^2 := by
      apply sq_ge_one_of_odd
      unfold pivot Y; have := vecParity x (shell x i 18) a; rw [shell_card,p] at this
      have := Xpm x v a; have := Xpm x i a; have := Xpm x j a; have := Xpm x k a; omega
    nlinarith only [w,Xsq x v a]
  have u := (sum_le_sum (s:=univ) (fun a _ => l a)).trans (pivotNorm g p e f h)
  have t : ip (X x v) (Y x i) = 5-2*toll x i v := by
    rw [ipShell]; have z (b : Fin m) : dot x v b = 1-2*delta x b v := by unfold delta; rw [dot_dist,Dsymm]; ring
    simp only [z,sum_sub_distrib,← mul_sum,toll,sum_const,nsmul_eq_mul,shell_card,p,mul_one]
  have y (u : Fin m) : ip (X x v) (X x u) = 1-2*delta x u v := by unfold delta; rw [ipLine,Dsymm]; ring
  have d := y i; have w := y j; have z := y k; unfold ip at *
  simp only [pivot,mul_add,mul_left_comm (X x v _) (3:ℤ),sum_add_distrib,← mul_sum] at u; omega

end A25.EvenCase
