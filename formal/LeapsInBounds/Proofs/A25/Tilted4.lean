import LeapsInBounds.Proofs.A25.Balance4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma tiltedSOS (g : Good x) (i j : I) (d c : ℕ) (r t b : ℤ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (e : t=0 ∨ D x i j=22) (fd : (d:ℤ) ≤ deg x 18 i) (fc : (c:ℤ) ≤ deg x 16 i)
    (odd : (r+t+b*d+c)%2=1) :
    25 ≤ 25*(r^2+t^2)-38*r*t+b^2*((d:ℤ)^2+24*d)+((c:ℤ)^2+24*c)+2*b*(d*(c:ℤ))-
      22*r*b*d-14*r*c+2*t*b*d+2*t*c := by
  obtain ⟨V,v,n⟩ := exists_subset_card_eq (show d ≤ (shell x i 18).card by have := shell_card x i 18;omega)
  obtain ⟨W,w,m⟩ := exists_subset_card_eq (show c ≤ (shell x i 16).card by have := shell_card x i 16;omega)
  have dis : Disjoint V W := by
    apply disjoint_left.mpr;intro u l h;have := (mem_filter.mp (v l)).2;have := (mem_filter.mp (w h)).2;omega
  have u1 : (∑ a, X x i a*X x j a)*t = -19*t := by
    change dot x i j*t= _;rcases e with f|f
    · simp [f]
    rw [dot_dist,f];ring
  have u2 : (∑ u ∈ V, dot x i u)= -11*(d:ℤ) := by
    have l (u : I) (hu : u ∈ V) : dot x i u = -11 := by rw [dot_dist,(mem_filter.mp (v hu)).2];decide
    rw [sum_congr rfl l,sum_const,n,nsmul_eq_mul];ring
  have u3 : (∑ u ∈ W, dot x i u)= -7*(c:ℤ) := by
    have l (u : I) (hu : u ∈ W) : dot x i u = -7 := by rw [dot_dist,(mem_filter.mp (w hu)).2];decide
    rw [sum_congr rfl l,sum_const,m,nsmul_eq_mul];ring
  have u4 : t*(∑ u ∈ V, dot x j u) ≤ t*d := by
    rcases e with f|f
    · simp [f]
    apply mul_le_mul_of_nonneg_left _ ht
    have z (u : I) (hu : u ∈ V) : dot x j u ≤ 1 := dotMax g (by rintro rfl;have := (mem_filter.mp (v hu)).2;omega)
    simpa [n] using sum_le_sum z
  have u5 : t*(∑ u ∈ W, dot x j u) ≤ t*c := by
    rcases e with f|f
    · simp [f]
    apply mul_le_mul_of_nonneg_left _ ht
    have z (u : I) (hu : u ∈ W) : dot x j u ≤ 1 := dotMax g (by rintro rfl;have := (mem_filter.mp (w hu)).2;omega)
    simpa [m] using sum_le_sum z
  have z (a : J) : 1 ≤ r^2+t^2+b^2*vec x V a^2+vec x W a^2+2*r*t*(X x i a*X x j a)+
      2*r*b*(X x i a*vec x V a)+2*r*(X x i a*vec x W a)+2*t*b*(X x j a*vec x V a)+
      2*t*(X x j a*vec x W a)+2*b*(vec x V a*vec x W a) := by
    have y : 1 ≤ (r*X x i a+t*X x j a+b*vec x V a+vec x W a)^2 := by
      apply sq_ge_one_of_odd;have p := vecParity x V a;have q := vecParity x W a;rw [n] at p;rw [m] at q
      have l : b*vec x V a%2=b*d%2 := by rw [Int.mul_emod,p,← Int.mul_emod]
      rcases Xpm x i a with u|u <;> rcases Xpm x j a with f|f <;> rw [u,f] <;> omega
    rw [add_sq,add_sq,add_sq,mul_pow,mul_pow,Xsq,Xsq] at y;nlinarith only [y]
  have l := sum_le_sum (s:=univ) (fun a _ => z a)
  simp only [sum_add_distrib,← mul_sum,rowVec,u2,u3,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at l
  have vv := vecBound g V;have ww := vecBound g W;have vw := crossBound g V W dis
  rw [n] at vv;rw [m] at ww;rw [n,m] at vw
  nlinarith only [l,ww,u5,congrArg (fun a => r*a) u1,mul_le_mul_of_nonneg_left vv (sq_nonneg b),
    mul_le_mul_of_nonneg_left u4 hb,mul_le_mul_of_nonneg_left vw hb]


lemma tilted22 (g : Good x) (e : D x i j=22) : deg x 16 i ≤ 8 ∧
    H x i=58-4*deg x 14 i-8*deg x 16 i := by
  constructor
  · by_contra! bad
    have y := tiltedSOS g i j 0 9 5 3 0 (by decide) (by decide) (.inr e) (by simpa using deg_nn x 18 i) (by omega) (by decide)
    norm_num at y
  have := rowH g i; have := farIso g (show 20 ≤ D x i j by omega);have t := degHere x i j;rw [e] at t
  have := deg_nn x 20 i;have := deg_nn x 24 i;omega

end A25.EvenCase
