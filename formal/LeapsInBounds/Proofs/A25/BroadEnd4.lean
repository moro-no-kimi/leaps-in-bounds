import LeapsInBounds.Proofs.A25.BroadHit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {f h : J → ℤ} {E : J → J → ℤ} {U V : Finset J}
lemma broadCharge (g : Good x) (z : leanRoot x i) (p : BroadPatch x a b f h E U V)
    (r : f a*X x i a+f b*X x i b=0) (pa : f a*signStar x i a= -1) (pb : f b*signStar x i b= -1) :
    |patchEval x E i| ≤ 24 := by
  have t := broadBulk g z p r pa pb
  have h := broadH p i;rw [(leanRootFacts g z).2.2.1,r] at h
  have row (v : J) : (if v ∈ U then (8:ℤ) else 0)+|X x i v*patchErr x E i v| ≤ 4*(1+X x i v*signStar x i v) := by
    have := patchPM g z v;have := pulseSixteen g z v
    have q : |X x i v*patchErr x E i v|=|patchErr x E i v| := by rcases Xpm x i v with u|u <;> simp [u]
    rw [q]
    by_cases n : f v=0
    · have u : v ∉ U := fun e => (p.ordinary v e).1 n
      rw [ite_eq_right u]
      have w := broadQuiet p i v n;have := broadSmall p i v
      have l := abs_lt.mp (broadSmall p i v)
      rcases le_total 0 (patchErr x E i v) with ev|ev
      · rw [abs_of_nonneg ev];omega
      rw [abs_of_nonpos ev];omega
    simp only [patchErr,p.exactA v n,zero_mul,sum_const_zero,abs_zero];split
    · rename_i hv;have := broadActive p i v hv;omega
    omega
  have w := sum_le_sum (s:=univ) fun v _ => row v
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin] at w
  have e := sideRoot x z.1;unfold ip at e;rw [e] at w;have := p.active
  exact (abs_sum_le_sum_abs _ _).trans (by omega)
lemma broadSquare (g : Good x) (z : leanRoot x i) (p : BroadPatch x a b f h E U V) (r : f a*X x i a+f b*X x i b=0) :
    -22+48*deg x 16 i=2*(9-4*deg x 16 i)^2+2*ip (X x i) h^2+8+patchEval x E i := by
  have e := (rootLift g z).1
  have hh := broadH p i;rw [(leanRootFacts g z).2.2.1,r] at hh
  have u : ip (X x i) f=9-4*deg x 16 i := by omega
  have t : f a*X x i a*(f b*X x i b)= -1 := by
    have l : (f a*X x i a)^2=1 := by rw [mul_pow,Xsq];rcases p.left with w|w <;> rw [w] <;> decide
    nlinarith only [l,congrArg (fun k => k*(f a*X x i a)) r]
  rw [← e,← u,show (8:ℤ)= -8*(f a*X x i a*(f b*X x i b)) by rw [t];decide,
    ← markLine f (X x i) a,← markLine f (X x i) b]
  simp only [broadRow p,← markLine f (X x i) a,← markLine f (X x i) b]
  let y := X x i
  have q : (∑ v, y v*(2*f v*ip y f+2*h v*ip y h-4*markAt f a v*ip y (markAt f b)-
      4*markAt f b v*ip y (markAt f a)+patchErr x E i v))=
      2*ip y f*ip y f+2*ip y h*ip y h-4*ip y (markAt f a)*ip y (markAt f b)-
      4*ip y (markAt f b)*ip y (markAt f a)+patchEval x E i := by
    have t0 (u : J → ℤ) (d : ℤ) : (∑ v, y v*u v*d)=ip y u*d := by rw [← sum_mul];rfl
    have t1 (v : J) : y v*(2*f v*ip y f+2*h v*ip y h-4*markAt f a v*ip y (markAt f b)-
        4*markAt f b v*ip y (markAt f a)+patchErr x E i v)=
        y v*f v*(2*ip y f)+y v*h v*(2*ip y h)-y v*markAt f a v*(4*ip y (markAt f b))-
        y v*markAt f b v*(4*ip y (markAt f a))+y v*patchErr x E i v := by ring
    simp only [t1,sum_add_distrib,sum_sub_distrib,t0];unfold patchEval y;ring
  rw [q];unfold y;ring


theorem noBroadPatch (g : Good x) (m : S x ≤ 30) (a b : J) (f h : J → ℤ) (E : J → J → ℤ) (U V : Finset J) :
    ¬ BroadPatch x a b f h E U V := by
  intro p
  obtain ⟨i,z,r,pa,pb⟩ := broadMixed g m p
  exact patchImpossible _ _ _ (deg_nn x 16 i) (leanRootFacts g z).2.1 (broadBulk g z p r pa pb)
    (broadCharge g z p r pa pb) (broadSquare g z p r)

end A25.EvenCase
