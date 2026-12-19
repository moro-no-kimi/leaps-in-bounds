import LeapsInBounds.Proofs.A25.Burden4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma duoLow (g : Good x) (e : D x i j=20) :
    3*(-12*(deg x 18 i+deg x 18 j)-6*(deg x 16 i+deg x 16 j)-
      2*(∑ v ∈ both x i j 18, H x v)-(∑ v ∈ both x i j 16, H x v)) ≤ 40*S x := by
  let F := both x i j 18; let C := both x i j 16
  have dis : Disjoint F C := by
    apply disjoint_left.mpr;intro v h l;have := inBoth.mp h;have := inBoth.mp l;have := perimeter x i j v;omega
  have t := sum_le_sum_of_subset_of_nonneg (f:=burden x) (subset_univ (F ∪ C))
    (fun v _ _ => by unfold burden;split <;> omega)
  rw [sum_union dis] at t
  have y (v : I) (hv : v ∈ F) : -12-2*H x v ≤ burden x v := by
    have r : 1 ≤ deg x 18 v := by
      rcases inBoth.mp hv with h|h
      · have l := degHere x v i;rw [Dsymm,h] at l;exact l
      have l := degHere x v j;rw [Dsymm,h] at l;exact l
    unfold burden;split <;> omega
  have z (v : I) (_ : v ∈ C) : -6-H x v ≤ burden x v := by unfold burden;split <;> omega
  have a := sum_le_sum y;have b := sum_le_sum z
  unfold F C at *
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,cardBoth x i j e.ge 18 (by decide),
    cardBoth x i j e.ge 16 (by decide)] at a b
  linarith only [burdenTotal g,t,a,b]
lemma offsetSign (x : Code 54) (i j : I) (e : D x i j=20) (L : J → ℤ) (l : ∀ a, L a^2 ≤ 1) :
    4*(∑ a, L a*s x a) ≤ A x+4*parityCount x-4*(H x i+H x j)+80+8*(∑ a, U x i j a*L a) := by
  have q (a : J) : 4*(L a*s x a) ≤ s x a^2+4*ev x a-4*(X x i a*s x a+X x j a*s x a)+
      4*U x i j a^2+8*(U x i j a*L a) := by
    have t := l a
    rcases classVal x a with v|v
    · have p : (s x a-2*U x i j a)%4=0 := by
        unfold U ev at *; have := s_eq x a;have := Xpm x i a;have := Xpm x j a;omega
      have u : -1 ≤ L a ∧ L a ≤ 1 := by constructor <;> nlinarith
      have w : (s x a-2*U x i j a)^2 ≥ 4*(L a*(s x a-2*U x i j a)) := by
        rcases (show s x a-2*U x i j a ≤ -4 ∨ s x a-2*U x i j a=0 ∨ 4 ≤ s x a-2*U x i j a by omega) with r|r|r
        · nlinarith only [r,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L a+1 by omega) (show s x a-2*U x i j a ≤ 0 by omega),
            mul_nonneg_of_nonpos_of_nonpos (show s x a-2*U x i j a+4 ≤ 0 by omega) (show s x a-2*U x i j a ≤ 0 by omega)]
        · rw [r];simp
        nlinarith only [mul_nonneg (show 0 ≤ 1-L a by omega) (show 0 ≤ s x a-2*U x i j a by omega),
          mul_nonneg (show 0 ≤ s x a-2*U x i j a-4 by omega) (show 0 ≤ s x a-2*U x i j a by omega)]
      unfold U at w ⊢;rw [v];nlinarith only [w]
    rw [v];unfold U;nlinarith only [t,sq_nonneg (s x a-2*(X x i a+X x j a)-2*L a)]
  have z := sum_le_sum (s:=univ) (fun a _ => q a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,U2,e] at z;unfold A H parityCount;linarith only [z]

end A25.EvenCase
