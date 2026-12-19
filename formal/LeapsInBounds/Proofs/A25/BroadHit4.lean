import LeapsInBounds.Proofs.A25.BroadForm4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {f h : J → ℤ} {E : J → J → ℤ} {U V : Finset J}

lemma pinPoint (g : Good x) (z : leanRoot x i) (v : J) {u : ℤ} (s0 : u=1 ∨ u= -1)
    (hp : u*pulse x i v=H x i+2+4*(u*X x i v)) : u*signStar x i v= -1 := by
  have t := (leanRootFacts g z).2.2.1;have p := pulseSixteen g z v
  rcases s0 with rfl|rfl <;> rcases Xpm x i v with l|l <;> rw [l] at p hp <;> have := starPM g z.1 v <;> omega

lemma broadMixed (g : Good x) (m : S x ≤ 30) (p : BroadPatch x a b f h E U V) :
    ∃ i, leanRoot x i ∧ f a*X x i a+f b*X x i b=0 ∧ f a*signStar x i a= -1 ∧ f b*signStar x i b= -1 := by
  obtain ⟨l,r,t⟩ := broadGram p
  obtain ⟨i,z,w⟩ := windEscape g m p.ne p.left p.right l r t
  obtain ⟨y,v⟩ := broadEnds p i;have d := broadH p i
  have pa := pinPoint g z a p.left (by omega)
  have pb := pinPoint g z b p.right (by omega)
  refine ⟨i,z,?_,pa,pb⟩
  have n : f a*X x i a≠f b*X x i b := fun e => w ⟨e,pa,pb⟩
  have := facePM x a p.left i;have := facePM x b p.right i;omega

lemma broadBulk (g : Good x) (z : leanRoot x i) (p : BroadPatch x a b f h E U V)
    (r : f a*X x i a+f b*X x i b=0) (pa : f a*signStar x i a= -1) (pb : f b*signStar x i b= -1) :
    (2*ip (X x i) h-8*deg x 16 i)%16=8 := by
  have e := broadH p i;rw [(leanRootFacts g z).2.2.1,r] at e
  have ha : X x i a*signStar x i a= -(f a*X x i a) := by
    rcases p.left with l|l <;> rw [l] at pa ⊢ <;> rw [show signStar x i a= _ from (show signStar x i a= -f a by rw [l];omega),l] <;> ring
  have hb : X x i b*signStar x i b= -(f b*X x i b) := by
    rcases p.right with l|l <;> rw [l] at pb ⊢ <;> rw [show signStar x i b= _ from (show signStar x i b= -f b by rw [l];omega),l] <;> ring
  by_contra n
  let F (v : J) := 1+X x i v*signStar x i v
  have row (v : J) : (if v ∈ U then (2:ℤ) else 0)+(if v ∈ V then (2:ℤ) else 0)+
      (if v=a then F a else 0)+(if v=b then F b else 0) ≤ F v := by
    unfold F
    have := patchPM g z v;have := pulseSixteen g z v
    by_cases y : v ∈ V
    · obtain ⟨l,w⟩ := p.fixed v y
      have u : v ∉ U := fun e => (p.ordinary v e).1 l
      have q := broadQuiet p i v l; simp only [patchErr,w,zero_mul,sum_const_zero] at q
      have v1 : v≠a := by intro h;rw [h] at l;have := p.left;omega
      have v2 : v≠b := by intro h;rw [h] at l;have := p.right;omega
      rw [ite_eq_right u,ite_eq_left y,ite_eq_right v1,ite_eq_right v2];omega
    rw [ite_eq_right y];split
    · rename_i hv;have := broadActive p i v hv
      rw [ite_eq_right (p.ordinary v hv).2.1,ite_eq_right (p.ordinary v hv).2.2];omega
    by_cases l : v=a
    · subst v;simp [p.ne]
    rw [ite_eq_right l];by_cases l' : v=b
    · subst v;simp
    rw [ite_eq_right l'];omega
  have w := sum_le_sum (s:=univ) fun v _ => row v
  simp only [F,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at w
  have y := sideRoot x z.1;unfold ip at y;rw [y] at w;have := p.bulk;have := p.active;omega

end A25.EvenCase
