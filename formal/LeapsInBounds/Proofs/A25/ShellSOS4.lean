import LeapsInBounds.Proofs.A25.Touch4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma pastLink (g : Good x) (i : I) :
    ∑ a, vec x (shell x i 16) a*vec x (shell x i 14) a ≤ deg x 16 i*deg x 14 i - 8*link x i := by
  have z (k : I) (hk : k ∈ shell x i 16) (j : I) (hj : j ∈ shell x i 14) :
      dot x k j ≤ 1-8*E x 16 k j := by
    have n : k ≠ j := by rintro rfl; have := (mem_filter.mp hk).2; have := (mem_filter.mp hj).2; omega
    unfold E; split
    · rename_i e; rw [dot_dist,e]; decide
    simpa using dotMax g n
  have h := sum_le_sum (s:=shell x i 16) (fun k hk => sum_le_sum (s:=shell x i 14) (z k hk))
  rw [crossVec]; simpa only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,shell_card,mul_one,link] using h
lemma shellSOS (g : Good x) (p : deg x 18 i = 5) (r : ℤ) :
    4*wedge x i+16*link x i+25*((r+1+deg x 16 i+deg x 14 i)%2) ≤
      25*r^2+145+deg x 16 i^2+34*deg x 16 i+deg x 14 i^2+34*deg x 14 i-
      110*r-14*r*deg x 16 i-6*r*deg x 14 i+2*deg x 16 i*deg x 14 i := by
  let U := shell x i 18
  let T := shell x i 16
  let L := shell x i 14
  have n : (U.card:ℤ) = 5 := (shell_card x i 18).trans p
  have m : (T.card:ℤ) = deg x 16 i := shell_card x i 16
  have l : (L.card:ℤ) = deg x 14 i := shell_card x i 14
  have dis : Disjoint U T := by
    apply disjoint_left.mpr; intro k a b; have := (mem_filter.mp a).2; have := (mem_filter.mp b).2; omega
  have ds : Disjoint U L := by
    apply disjoint_left.mpr; intro k a b; have := (mem_filter.mp a).2; have := (mem_filter.mp b).2; omega
  have z (a : J) : (r+1+deg x 16 i+deg x 14 i)%2 ≤ r^2+vec x U a^2+vec x T a^2+vec x L a^2+
      2*r*(X x i a*vec x U a)+2*r*(X x i a*vec x T a)+2*r*(X x i a*vec x L a)+
      2*(vec x U a*vec x T a)+2*(vec x U a*vec x L a)+2*(vec x T a*vec x L a) := by
    have y : (r+1+deg x 16 i+deg x 14 i)%2 ≤ (r*X x i a+vec x U a+vec x T a+vec x L a)^2 := by
      rcases Int.emod_two_eq_zero_or_one (r+1+deg x 16 i+deg x 14 i) with f|f
      · rw [f]; exact sq_nonneg _
      rw [f]; apply sq_ge_one_of_odd; have := vecParity x U a; have := vecParity x T a; have := vecParity x L a
      rcases Xpm x i a with b|b <;> rw [b] <;> omega
    rw [add_sq,add_sq,add_sq,mul_pow,Xsq] at y; nlinarith only [y]
  have a (v : I) (hv : v ∈ U) : dot x i v = -11 := by rw [dot_dist,(mem_filter.mp hv).2]; decide
  have b (v : I) (hv : v ∈ T) : dot x i v = -7 := by rw [dot_dist,(mem_filter.mp hv).2]; decide
  have w (v : I) (hv : v ∈ L) : dot x i v = -3 := by rw [dot_dist,(mem_filter.mp hv).2]; decide
  have y := sum_le_sum (s:=univ) (fun a _ => z a)
  simp only [sum_add_distrib,← mul_sum,rowVec,sum_congr rfl a,sum_congr rfl b,sum_congr rfl w,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_ofNat,n,m,l] at y
  have h := vecBound g U; have f := vecBound g T; have t := crossBound g U T dis; have u := crossBound g U L ds
  rw [n] at h t u; rw [m] at f t; rw [l] at u
  unfold U T L at *; nlinarith only [h,f,t,u,y,pastLink g i,gapSum g i]

end A25.EvenCase
