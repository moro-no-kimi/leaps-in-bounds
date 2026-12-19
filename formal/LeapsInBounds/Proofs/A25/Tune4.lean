import LeapsInBounds.Proofs.A25.Signal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma toneDelta (T : Finset J) (M : J → J → ℤ) (X f : J → ℤ)
    (sy : ∀ a b, M a b=M b a) (sg : ∀ a ∈ T, ∀ b ∈ T, M a b=1 ∨ M a b= -1)
    (sx : ∀ a, X a=1 ∨ X a= -1) (line : ∀ a ∈ T, (∑ c ∈ T, M a c*X c) = -2*f a)
    (a b : J) (ha : a ∈ T) (hb : b ∈ T) :
    f a-M a b*f b ≤ ∑ c ∈ T, snag M a b c := by
  have v (c : J) (hc : c ∈ T) : M a b*(M b c*X c)-M a c*X c ≤ 2*snag M a b c := by
    unfold snag; rw [sy c a]; rcases sg a ha b hb with u|u <;> rcases sg b hb c hc with w|w <;>
      rcases sg a ha c hc with y|y <;> rcases sx c with z|z <;> rw [u,w,y,z] <;> decide
  have h := sum_le_sum v; rw [sum_sub_distrib,← mul_sum,← mul_sum,line a ha,line b hb] at h; linarith only [h]
lemma toneGap (T : Finset J) (M : J → J → ℤ) (X f : J → ℤ)
    (sy : ∀ a b, M a b=M b a) (sg : ∀ a ∈ T, ∀ b ∈ T, M a b=1 ∨ M a b= -1)
    (sx : ∀ a, X a=1 ∨ X a= -1) (line : ∀ a ∈ T, (∑ c ∈ T, M a c*X c) = -2*f a)
    (a b : J) (ha : a ∈ T) (hb : b ∈ T) (ev : ∀ c, f c%2=0) :
    0 ≤ (∑ c ∈ T, snag M a b c) ∧ ((∑ c ∈ T, snag M a b c)<2 → f a=M a b*f b) := by
  have y := toneDelta T M X f sy sg sx line a b ha hb
  have l := toneDelta T M (fun a => -X a) (fun a => -f a) sy sg (fun a => by have := sx a; omega)
    (by intro a h; simp only [mul_neg,sum_neg_distrib,line a h]) a b ha hb
  have := ev a; have := ev b
  rcases sg a ha b hb with t|t <;> rw [t] at l y ⊢ <;> omega
lemma tuneCell (u v w z t p r : ℤ) (a : u=1 ∨ u= -1) (b : v=1 ∨ v= -1) (c : w=1 ∨ w= -1)
    (d : z=1 ∨ z= -1) (e : t=1 ∨ t= -1) (n : 0 ≤ r) (h : r<2 → p=t*(u+3*z+2*(v+w)))
    (m : 0 ≤ p) (ev : p%2=0) :
    ((p=0 ∨ p=6) → 2 ≤ r+2*(if v=w then 1 else 0)) ∧
    (p=2 → 1+t*u ≤ r+2*((if u=v then 1 else 0)*(if u=w then 1 else 0))) ∧
    (p≠0 → p≠2 → p≠6 → 1 ≤ t*u+r) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    rcases e with rfl|rfl <;> norm_num at * <;> omega
lemma sameBit (x : Code 54) (i j : I) (a : J) : Z x i j a = if X x i a=X x j a then 1 else 0 := by
  unfold Z X; cases x i a <;> cases x j a <;> decide
lemma weakTone (g : Good x) (d : N x 18=270) (i j k : I) (n : j ≠ k) (b : deg x 14 i=0)
    (c : shell x i 16 = {j,k}) (m : missing x=0) (a : A x=36) (l : parityCount x=9) (u : J) (hu : u ∈ quiet x) :
    5 ≤ ∑ v ∈ quiet x, ∑ w ∈ quiet x, snag (tint x) u v w := by
  have y := quietEquation g d i j k n b c m a l
  have h := (regular54 g d i).1
  have z := toneEven g h j k
  have sz := quietSize x l
  obtain ⟨s,ps,ns⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ 0 ≤ s*localTone x i j k u := by
    rcases le_total 0 (localTone x i j k u) with f|f
    · exact ⟨1,.inl rfl,by omega⟩
    exact ⟨-1,.inr rfl,by omega⟩
  let p := s*localTone x i j k u
  let t := fun v => s*(tint x u v*X x i v)
  let r := fun v => ∑ w ∈ quiet x, snag (tint x) u v w
  have st : (∑ v ∈ quiet x, t v) = -2*p := by unfold t p; rw [← mul_sum,y u hu]; ring
  have p2 : p%2=0 := by have := z u; unfold p; rcases ps with f|f <;> rw [f] <;> omega
  have sg := quietPM g m
  have sy (a b : J) : tint x a b=tint x b a := by unfold tint; rw [liftRev]
  have site (v : J) (hv : v ∈ quiet x) :
      ((p=0 ∨ p=6) → 2 ≤ r v + 2*Z x j k v) ∧
      (p=2 → 1+t v ≤ r v+2*(Z x i j v*Z x i k v)) ∧
      (p≠0 → p≠2 → p≠6 → 1 ≤ t v+r v) := by
    obtain ⟨nn,ee⟩ := toneGap _ _ _ _ sy sg (Xpm x i) y u v hu hv z
    simp only [sameBit,t]
    have sm : s*tint x u v=1 ∨ s*tint x u v= -1 := by
      rcases ps with q|q <;> rw [q] <;> have := sg u hu v hv <;> omega
    have eq (f : r v < 2) : p=s*tint x u v*(X x i v+3*signStar x i v+2*(X x j v+X x k v)) := by
      unfold p; rw [ee f,mul_assoc]; rfl
    rw [← mul_assoc s (tint x u v)]
    exact tuneCell _ _ _ _ _ _ _ (Xpm x i v) (Xpm x j v) (Xpm x k v) (starPM g h v) sm nn eq ns p2
  have low : 12 ≤ D x j k := (g j k n).1
  change 5 ≤ ∑ v ∈ quiet x, r v
  by_cases e : p=0 ∨ p=6
  · have q := sum_le_sum (s:=quiet x) (fun v hv => (site v hv).1 e)
    have r1 := sum_le_sum_of_subset_of_nonneg (f:=Z x j k) (subset_univ (quiet x))
      (fun v _ _ => by unfold Z; split <;> decide)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz] at q; rw [sizeZ] at r1; omega
  by_cases e2 : p=2
  · have q := sum_le_sum (s:=quiet x) (fun v hv => (site v hv).2.1 e2)
    have r1 := sum_le_sum_of_subset_of_nonneg (f:=fun v => Z x i j v*Z x i k v) (subset_univ (quiet x))
      (fun v _ _ => by unfold Z; split_ifs <;> decide)
    have e1 : D x i j=16 := (mem_filter.mp (show j ∈ shell x i 16 by simp [c])).2
    have f1 : D x i k=16 := (mem_filter.mp (show k ∈ shell x i 16 by simp [c])).2
    rw [sum_add_distrib,sum_add_distrib,st,← mul_sum,sum_const,nsmul_eq_mul,sz] at q
    have := meetZ x i j k; omega
  have q := sum_le_sum (s:=quiet x) (fun v hv => (site v hv).2.2 (by omega) e2 (by omega))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sz,st] at q; omega

end A25.EvenCase