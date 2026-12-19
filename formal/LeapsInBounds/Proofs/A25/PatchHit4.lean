import LeapsInBounds.Proofs.A25.PatchForm4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {f h : J → ℤ} {E : J → J → ℤ} {U V : Finset J}

lemma patchPM (g : Good x) (z : leanRoot x i) (v : J) :
    X x i v*signStar x i v=1 ∨ X x i v*signStar x i v= -1 := by
  rcases Xpm x i v with l|l <;> rcases starPM g z.1 v with m|m <;> rw [l,m] <;> decide
lemma patchBulk (g : Good x) (z : leanRoot x i) (p : SmallPatch x a b f h E U V) :
    (2*ip (X x i) h-8*deg x 16 i)%16=8 := by
  have t (v : J) (hv : v ∈ V) : X x i v*signStar x i v= -1 ∨ (2*ip (X x i) h-8*deg x 16 i)%16=0 := by
    obtain ⟨l,w⟩ := p.fixed v hv
    have q := patchQuiet p i v l; simp only [patchErr,w,zero_mul,sum_const_zero] at q
    have := patchPM g z v;have := pulseSixteen g z v;omega
  by_cases d : (2*ip (X x i) h-8*deg x 16 i)%16=0
  · have row (v : J) : (if v ∈ V then (2:ℤ) else 0) ≤ 1+X x i v*signStar x i v := by
      have := patchPM g z v;split
      · rename_i hv;obtain ⟨l,w⟩ := p.fixed v hv
        have q := patchQuiet p i v l; simp only [patchErr,w,zero_mul,sum_const_zero] at q
        have := pulseSixteen g z v;omega
      omega
    have w := sum_le_sum (s:=univ) fun v _ => row v
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at w
    have e := sideRoot x z.1;unfold ip at e;rw [e] at w;have := p.bulk;omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<V.card by have := p.bulk;omega)
  obtain ⟨l,w⟩ := p.fixed v hv
  have q := patchQuiet p i v l; simp only [patchErr,w,zero_mul,sum_const_zero] at q
  have := t v hv;have := pulseSixteen g z v;omega

theorem patchOpposite (g : Good x) (z : leanRoot x i) (p : SmallPatch x a b f h E U V) :
    f a*X x i a+f b*X x i b=0 := by
  have t := patchBulk g z p
  have h := patchH p i;rw [(leanRootFacts g z).2.2.1] at h
  have hh (v : J) (r : f v=1 ∨ f v= -1) : f v*X x i v=1 ∨ f v*X x i v= -1 := by
    rcases r with l|l <;> rcases Xpm x i v with u|u <;> rw [l,u] <;> decide
  have := hh a p.left;have := hh b p.right
  by_contra n
  have fail : (2*(ip (X x i) f-1)-8*deg x 16 i)%16=8 := by omega
  have row (v : J) : (if v ∈ U then (2:ℤ) else 0)+(if v ∈ V then (2:ℤ) else 0) ≤ 1-X x i v*signStar x i v := by
    have := patchPM g z v;have := pulseSixteen g z v
    by_cases y : v ∈ V
    · obtain ⟨l,w⟩ := p.fixed v y
      have u : v ∉ U := fun e => (p.ordinary v e).1 l
      have q := patchQuiet p i v l; simp only [patchErr,w,zero_mul,sum_const_zero] at q
      rw [ite_eq_right u,ite_eq_left y];omega
    rw [ite_eq_right y];split
    · rename_i hv;have := patchActive p i v hv;omega
    omega
  have w := sum_le_sum (s:=univ) fun v _ => row v
  simp only [sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at w
  have e := sideRoot x z.1;unfold ip at e;rw [e] at w;have := p.bulk;have := p.active;omega

end A25.EvenCase
