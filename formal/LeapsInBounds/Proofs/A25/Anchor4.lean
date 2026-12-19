import LeapsInBounds.Proofs.A25.Fan4
import LeapsInBounds.Proofs.A25.Residual4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j : I}

lemma pairProjection (x : Code 54) (i j : I) (r : ℤ) :
    2*r*(H x i+H x j) ≤ A x+r^2*(100-4*D x i j) := by
  have u := sum_nonneg (s:=univ) (fun a _ => show 0 ≤ s x a ^ 2 + r^2*U x i j a ^ 2 -
      2*r*(U x i j a*s x a) by nlinarith only [sq_nonneg (s x a-r*U x i j a)])
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,U2] at u
  simp only [U,add_mul,sum_add_distrib] at u; unfold H A; linarith only [u]

def anchorE (x : Code 54) (i j : I) := ∑ v, (dot x i v + dot x j v)^2
lemma anchorRows (g : Good x) (e : D x i j = 20) :
    408 + 96*(deg x 18 i+deg x 18 j) + 32*(deg x 16 i+deg x 16 j) ≤ anchorE x i j := by
  have l (v : I) : 4 + (if i=v then 96 else 0) + (if j=v then 96 else 0) +
      96*(E x 18 i v+E x 18 j v) + 32*(E x 16 i v+E x 16 j v) ≤ (dot x i v+dot x j v)^2 := by
    rw [dot_dist,dot_dist]
    have n : i ≠ j := by rintro rfl; rw [Dself] at e; omega
    by_cases a : i=v
    · subst v; have z : D x j i = 20 := by rw [Dsymm,e]
      norm_num [E,n,Ne.symm n,Dself,e,z]
    by_cases b : j=v
    · subst v; norm_num [E,n,Dself,e]
    have u := far20_neighbor g n a b e.ge
    have y := far20_neighbor g (Ne.symm n) b a (by rw [Dsymm,e])
    have t := perimeter x i j v; have f := g i v a; have h := g j v b
    rcases (show D x i v = 12 ∨ D x i v = 14 ∨ D x i v = 16 ∨ D x i v = 18 by omega) with r|r|r|r <;>
      rcases (show D x j v = 12 ∨ D x j v = 14 ∨ D x j v = 16 ∨ D x j v = 18 by omega) with s|s|s|s <;>
      norm_num [a,b,E,r,s]
  have z := sum_le_sum (s:=univ) (fun v _ => l v)
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at z
  unfold anchorE deg; unfold I at *; omega
lemma anchorCols (x : Code 54) (i j : I) :
    anchorE x i j = ∑ a, ∑ b, t x a b * (U x i j a * U x i j b) := by
  simp only [U,add_mul,mul_add,sum_add_distrib,gramFlip]
  unfold anchorE G2; simp only [← sum_add_distrib]; apply sum_congr rfl; intro v _; ring

def floorPair (x : Code 54) (a b : J) := 4*(1-ev x a-ev x b+2*ev x a*ev x b) + if a=b then 2912 else 0
lemma floorTotal (x : Code 54) : 74052 ≤ ∑ a, ∑ b, floorPair x a b := by
  let k := ∑ a, ev x a
  have y : 0 ≤ (k-12)*(k-13) := by
    rcases (show k ≤ 12 ∨ 13 ≤ k by omega) with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  unfold floorPair; simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold k at y; nlinarith only [y]
lemma anchorCell (x : Code 54) (i j : I) (r : ℤ) (a b : J) :
    floorPair x a b + r*(t x a b * (U x i j a * U x i j b)) ≤ t x a b ^ 2 +
      (4*r^2+4)*(Z x i j a * Z x i j b) + (if a=b then (216*r-4*r^2-4)*Z x i j a else 0) := by
  have st : floorPair x a b ≤ t x a b ^ 2 := small_pair54 x a b
  by_cases e : a=b
  · subst b; simp only [ite_true,tdiag] at st ⊢
    unfold U Z X at *
    cases x i a <;> cases x j a <;> norm_num [sg,bit] at * <;> nlinarith only [st]
  rw [ite_eq_right e]
  have u : floorPair x a b ≤ 4 := by
    rcases Int.emod_two_eq_zero_or_one (ones x a) with ha|ha <;>
      rcases Int.emod_two_eq_zero_or_one (ones x b) with hb|hb <;> norm_num [floorPair,ev,ha,hb,e]
  have l := sq_nonneg (t x a b-2*r); have p := sq_nonneg (t x a b+2*r)
  unfold U Z X
  cases x i a <;> cases x j a <;> cases x i b <;> cases x j b <;>
    norm_num [sg,bit] <;> nlinarith only [u,l,p,st]
lemma anchorBudget (g : Good x) (e : D x i j = 20) (r : ℤ) (hr : 0 ≤ r) :
    576 + r*(48*(deg x 18 i+deg x 18 j)+16*(deg x 16 i+deg x 16 j)-336) - 10*(4*r^2+4) ≤ B x := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => anchorCell x i j r a b))
  have eq : ∑ a, ∑ b, t x a b ^ 2 = 25*54^2 + 2*B x := by simpa [energy] using energy_eq g
  simp only [sum_add_distrib,← mul_sum,← sum_mul,← anchorCols,eq,sum_ite_eq,mem_univ,ite_true,sizeZ,e] at h
  nlinarith only [floorTotal x,h,mul_le_mul_of_nonneg_left (anchorRows g e) hr]
end A25.EvenCase