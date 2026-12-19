import LeapsInBounds.Proofs.A25.CheapEight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

/-- Deficiency distribution on an unbalanced eight-row component. -/
structure thinSet (x : Code 54) (a b : J) (F : Finset I) (f : I → ℤ) (W : ℤ) : Prop where
  ne : b ≠ a
  wp : 0 < W
  range : ∀ i ∈ F, 0 < f i ∧ f i < W
  wt : ∑ i ∈ F, f i=2*W
  small : F.card ≤ 5
  fixed : ∀ i ∈ F, ∀ j ∈ F, X x i a=X x j a ∧ X x i b=X x j b
  balance : ∀ c, ∀ i ∈ F, ∀ j ∈ F, X x i c ≠ X x j c → ∑ v ∈ F, f v*X x v c=0

lemma thinSet.split (p : thinSet x a b F f W) (c : J) (hi : i ∈ F) (hj : j ∈ F)
    (ne : X x i c ≠ X x j c) : ∑ v ∈ F.filter (fun v => X x v c=X x i c), f v=W := by
  have s := p.balance c i hi j hj ne
  have t (v : I) : 2*(if X x v c=X x i c then f v else 0)=f v+X x i c*(f v*X x v c) := by
    rcases Xpm x v c with l|l <;> rcases Xpm x i c with r|r <;> rw [l,r] <;> norm_num <;> ring
  have z := sum_congr (s₁:=F) rfl fun v _ => t v
  rw [← mul_sum,← sum_filter,sum_add_distrib,← mul_sum,p.wt,s,mul_zero,add_zero] at z;exact mul_left_cancel₀ (by decide : (2:ℤ)≠0) z

lemma thinSet.other (p : thinSet x a b F f W) (hi : i ∈ F) (hj : j ∈ F) (n : i≠j) :
    ∃ k ∈ F, k≠i ∧ k≠j := by
  by_contra! h
  have e : F={i,j} := by
    ext k;rw [mem_insert,mem_singleton];constructor
    · intro t;by_cases y : k=i
      · exact .inl y
      exact .inr (h k t y)
    rintro (rfl|rfl) <;> assumption
  have l := p.wt;rw [e,sum_pair n] at l;have := p.range i hi;have := p.range j hj;omega

/-- Two fixed signs leave only 23 places to separate the remaining rows. -/
lemma thinSet.pair (g : Good x) (p : thinSet x a b F f W) (hi : i ∈ F) (hj : j ∈ F) (n : i≠j) :
    f i+f j ≤ W := by
  obtain ⟨k,hk,ki,kj⟩ := p.other hi hj n
  have r : ∃ c, X x i c=X x j c ∧ X x i c≠X x k c := by
    by_contra! h
    have s (c : J) : 2*(if c=a then (1:ℤ) else 0)+2*(if c=b then (1:ℤ) else 0) ≤
        X x k c*X x i c+X x k c*X x j c := by
      by_cases m : c=a
      · subst c;rw [(p.fixed i hi k hk).1,(p.fixed j hj k hk).1,← sq,Xsq,ite_eq_left rfl,ite_eq_right p.ne.symm];decide
      by_cases y : c=b
      · subst c;rw [(p.fixed i hi k hk).2,(p.fixed j hj k hk).2,← sq,Xsq,ite_eq_right p.ne,ite_eq_left rfl];decide
      rw [ite_eq_right m,ite_eq_right y];have := h c
      rcases Xpm x k c with l|l <;> rcases Xpm x i c with r|r <;> rw [l,r] <;> have := Xpm x j c <;> omega
    have t := sum_le_sum (s:=univ) fun c _ => s c
    simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true] at t
    change _ ≤ dot x k i+dot x k j at t
    have := dotMax g ki;have := dotMax g kj;omega
  obtain ⟨c,r,y⟩ := r
  have z := p.split c hi hk y
  have v : ({i,j} : Finset I) ⊆ F.filter (fun v => X x v c=X x i c) := by simp [insert_subset_iff,singleton_subset_iff,hi,hj,r]
  have e := sum_le_sum_of_subset_of_nonneg (f:=f) v (fun v hv _ => (p.range v (mem_filter.mp hv).1).1.le)
  rw [sum_pair n,z] at e;exact e

end A25.EvenCase