import LeapsInBounds.Proofs.A25.Hundred4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def touch (x : Code 54) (i v : I) (r : ℤ) := ∑ j ∈ shell x i r, gap x v j
lemma touchDot (g : Good x) (e : D x i j = 14) (r : ℤ) (h : r ≠ 14) :
    (∑ u ∈ shell x i r, dot x j u) = deg x r i - 4*touch x i j r := by
  have z (u : I) (hu : u ∈ shell x i r) : dot x j u = 1-4*gap x j u := by
    have n : j ≠ u := by rintro rfl; have := (mem_filter.mp hu).2; omega
    simp [gapLine g,diagU,n]
  simp only [sum_congr rfl z,sum_sub_distrib,sum_const,nsmul_eq_mul,shell_card,mul_one,← mul_sum,touch]
/-- Test a distance-14 neighbor simultaneously against both heavier shells. -/
lemma touchSquare (g : Good x) (p : deg x 18 i = 5) (e : D x i j = 14) (r : ℤ)
    (odd : (r+deg x 16 i)%2 = 1) :
    8*(touch x i j 18+touch x i j 16) ≤ 25*r^2+155+deg x 16 i^2+36*deg x 16 i-116*r-14*r*deg x 16 i := by
  let U := shell x i 18
  let T := shell x i 16
  have n : (U.card:ℤ) = 5 := (shell_card x i 18).trans p
  have m : (T.card:ℤ) = deg x 16 i := shell_card x i 16
  have dis : Disjoint U T := by
    apply disjoint_left.mpr; intro k a b; have := (mem_filter.mp a).2; have := (mem_filter.mp b).2; omega
  have z (a : J) : 1 ≤ r^2+vec x U a^2+vec x T a^2+1+
      2*r*(X x i a*vec x U a)+2*r*(X x i a*vec x T a)+2*r*(X x i a*X x j a)+
      2*(vec x U a*vec x T a)+2*(X x j a*vec x U a)+2*(X x j a*vec x T a) := by
    have y : 1 ≤ (r*X x i a+vec x U a+vec x T a+X x j a)^2 := by
      apply sq_ge_one_of_odd; have := vecParity x U a; have := vecParity x T a
      rcases Xpm x i a with l|l <;> rw [l] <;> have := Xpm x j a <;> omega
    rw [add_sq,add_sq,add_sq,mul_pow,Xsq,Xsq] at y; nlinarith only [y]
  have a (v : I) (hv : v ∈ U) : dot x i v = -11 := by rw [dot_dist,(mem_filter.mp hv).2]; decide
  have b (v : I) (hv : v ∈ T) : dot x i v = -7 := by rw [dot_dist,(mem_filter.mp hv).2]; decide
  have w : (∑ a, X x i a*X x j a) = -3 := by change dot x i j = _; rw [dot_dist,e]; decide
  have y := sum_le_sum (s:=univ) (fun a _ => z a)
  have tu : (∑ u ∈ U, dot x j u) = 5 - 4*touch x i j 18 := by rw [touchDot g e 18 (by decide),p]
  have tt : (∑ u ∈ T, dot x j u) = deg x 16 i - 4*touch x i j 16 := touchDot g e 16 (by decide)
  simp only [sum_add_distrib,← mul_sum,rowVec,sum_congr rfl a,sum_congr rfl b,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_ofNat,n,m,w,tu,tt] at y
  have l := vecBound g U; have h := vecBound g T; have t := crossBound g U T dis
  rw [n] at l t; rw [m] at h t; nlinarith only [l,h,t,y]
lemma touchBound (g : Good x) (p : deg x 18 i = 5) (e : D x i j = 14) (c : deg x 16 i ≤ 2) :
    touch x i j 18+touch x i j 16 ≤ if deg x 16 i=2 then 3 else 4 := by
  have := deg_nn x 16 i
  rcases (show deg x 16 i=0 ∨ deg x 16 i=1 ∨ deg x 16 i=2 by omega) with h|h|h
  · have y := touchSquare g p e 3 (by omega); rw [h] at y ⊢; norm_num at *; omega
  · have y := touchSquare g p e 2 (by omega); rw [h] at y ⊢; norm_num at *; omega
  have y := touchSquare g p e 3 (by omega); rw [h] at y ⊢; norm_num at *; omega

end A25.EvenCase
