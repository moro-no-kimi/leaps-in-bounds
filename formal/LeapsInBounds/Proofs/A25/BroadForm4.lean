import LeapsInBounds.Proofs.A25.WindPrice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

/-- A signed two-block model with an active reversal and arbitrary quiet errors.
No fixed order of the columns, uniformity of the errors, or zero Gram loss is assumed. -/
structure BroadPatch (x : Code 54) (a b : J) (f h : J → ℤ) (E : J → J → ℤ) (U V : Finset J) : Prop where
  sites : ∀ v, splitSite f h v
  ne : a ≠ b
  left : f a=1 ∨ f a= -1
  right : f b=1 ∨ f b= -1
  active : 7 ≤ U.card
  ordinary : ∀ v ∈ U, f v≠0 ∧ v≠a ∧ v≠b
  bulk : 3 ≤ V.card
  fixed : ∀ v ∈ V, f v=0 ∧ ∀ w, E v w=0
  exactA : ∀ v, f v≠0 → ∀ w, E v w=0
  small : ∀ v, (∑ w, |E v w|)<16
  sums : ∀ v, s x v=2*f v-4*markAt f a v-4*markAt f b v
  lift : ∀ v w, liftR x v w=2*f v*f w+2*h v*h w-4*markAt f a v*markAt f b w-4*markAt f b v*markAt f a w+E v w

variable {a b : J} {f h : J → ℤ} {E : J → J → ℤ} {U V : Finset J}

lemma broadSmall (p : BroadPatch x a b f h E U V) (i : I) (v : J) : |patchErr x E i v| < 16 := by
  have t := abs_sum_le_sum_abs (fun w => E v w*X x i w) univ
  have q (w : J) : |E v w*X x i w|=|E v w| := by rcases Xpm x i w with l|l <;> simp [l]
  simp only [q] at t; exact t.trans_lt (p.small v)
lemma broadH (p : BroadPatch x a b f h E U V) (i : I) :
    H x i=2*ip (X x i) f-4*(f a*X x i a+f b*X x i b) := by
  rw [← markLine f (X x i) a,← markLine f (X x i) b]
  unfold H ip;simp only [p.sums,mul_sum,← sum_sub_distrib,← sum_add_distrib];apply sum_congr rfl;intro v _;ring
lemma broadRow (p : BroadPatch x a b f h E U V) (i : I) (v : J) :
    (∑ w, liftR x v w*X x i w)=2*f v*ip (X x i) f+2*h v*ip (X x i) h-
       4*markAt f a v*(f b*X x i b)-4*markAt f b v*(f a*X x i a)+patchErr x E i v := by
  rw [← markLine f (X x i) b,← markLine f (X x i) a];unfold ip patchErr
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib];apply sum_congr rfl;intro w _;rw [p.lift];ring
lemma broadActive (p : BroadPatch x a b f h E U V) (i : I) (v : J) (m : v ∈ U) :
    pulse x i v=2*(ip (X x i) f-1) ∨ pulse x i v= -2*(ip (X x i) f-1) := by
  obtain ⟨l,y,z⟩ := p.ordinary v m
  unfold pulse;rw [broadRow p,p.sums]
  simp only [patchErr,p.exactA v l,zero_mul,sum_const_zero,markAt,ite_eq_right y,ite_eq_right z]
  rcases p.sites v with ⟨w|w,t⟩|⟨w,_⟩
  · left;rw [w,t];ring
  · right;rw [w,t];ring
  contradiction
lemma broadQuiet (p : BroadPatch x a b f h E U V) (i : I) (v : J) (m : f v=0) :
    pulse x i v=2*ip (X x i) h+patchErr x E i v ∨ pulse x i v= -2*ip (X x i) h+patchErr x E i v := by
  have y : v≠a := by intro n;rw [n] at m;have := p.left;omega
  have z : v≠b := by intro n;rw [n] at m;have := p.right;omega
  unfold pulse;rw [broadRow p,p.sums]
  simp only [m,markAt,ite_eq_right y,ite_eq_right z]
  rcases p.sites v with ⟨w,_⟩|⟨_,w|w⟩
  · omega
  · left;rw [w];ring
  right;rw [w];ring


lemma broadEnds (p : BroadPatch x a b f h E U V) (i : I) :
    f a*pulse x i a=2*ip (X x i) f+2-4*(f b*X x i b) ∧
    f b*pulse x i b=2*ip (X x i) f+2-4*(f a*X x i a) := by
  have na : f a≠0 := by have := p.left;omega
  have nb : f b≠0 := by have := p.right;omega
  have ha : h a=0 := (Or.resolve_right (p.sites a) (fun y => na y.1)).2
  have hb : h b=0 := (Or.resolve_right (p.sites b) (fun y => nb y.1)).2
  unfold pulse;rw [broadRow p,broadRow p,p.sums,p.sums]
  simp only [patchErr,p.exactA a na,p.exactA b nb,zero_mul,sum_const_zero,markAt,ite_eq_right p.ne,
    ite_eq_right p.ne.symm,ite_true,ha,hb]
  constructor
  · rcases p.left with w|w <;> rw [w] <;> ring
  rcases p.right with w|w <;> rw [w] <;> ring

lemma broadGram (p : BroadPatch x a b f h E U V) :
    s x a= -2*f a ∧ s x b= -2*f b ∧ t x a b= -2*f a*f b := by
  have na : f a≠0 := by have := p.left;omega
  have ha : h a=0 := (Or.resolve_right (p.sites a) (fun y => na y.1)).2
  have y := p.lift a b;unfold liftR resid diagU at y
  rw [p.sums,p.sums]
  simp only [p.exactA a na,markAt,ite_eq_right p.ne,ite_eq_right p.ne.symm,ite_true,ha] at y ⊢
  refine ⟨by ring,by ring,?_⟩;linarith only [y]

end A25.EvenCase