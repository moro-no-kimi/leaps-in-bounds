import LeapsInBounds.Proofs.A25.Frost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma mediumAnchor (T : Finset J) (sz : (T.card:ℤ) = 16) (M : J → J → ℤ)
    (sy : ∀ a b, M a b=M b a) (sg : ∀ a ∈ T, ∀ b ∈ T, M a b=1 ∨ M a b= -1)
    (di : ∀ a ∈ T, M a a=1) (tot : (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, snag M a b c) ≤ 259) :
    ∃ a ∈ T, (∑ b ∈ T, ∑ c ∈ T, snag M a b c) ≤ 7 := by
  obtain ⟨r,hr,u⟩ : ∃ r ∈ T, (∑ b ∈ T, ∑ c ∈ T, snag M r b c) ≤ 16 := by
    by_contra! bad
    have h := sum_le_sum (s:=T) (fun r h => show (17:ℤ) ≤ ∑ b ∈ T, ∑ c ∈ T, snag M r b c by have := bad r h; omega)
    rw [sum_const,nsmul_eq_mul,sz] at h; omega
  refine ⟨r,hr,?_⟩
  let E := snag M r
  let D := fun a => ∑ c ∈ T, E a c
  let n := ∑ a ∈ T, D a
  have sn : n ≤ 16 := u
  have ne (a b : J) : 0 ≤ E a b := by have := snag01 M r a b; unfold E; omega
  have cost (a b : J) (ha : a ∈ T) (hb : b ∈ T) (e : E a b = 1) : 2*(D a+D b) ≤ n+2 := by
    have q : a ≠ b := by
      rintro rfl; unfold E snag at e; rw [di a ha,sy a r] at e; rcases sg r hr a ha with t|t <;> rw [t] at e <;> contradiction
    let U : Finset J := {a,b}
    have e0 (j : J) (hj : j ∈ T) : E j j=0 := by
      unfold E snag; rw [di j hj,sy j r]; rcases sg r hr j hj with t|t <;> rw [t] <;> decide
    have hU : U ⊆ T := by intro v hv; simp [U] at hv; rcases hv with rfl|rfl <;> assumption
    have y (v : J) (_ : v ∈ T \ U) : E a v+E b v ≤ D v := by
      have l := sum_le_sum_of_subset_of_nonneg (f:=E v) hU (fun i _ _ => ne v i)
      have sym (a : J) : E v a=E a v := snagRev M sy r v a
      simpa [U,q,sym a,sym b] using l
    have p := sum_le_sum y
    have u := sum_sdiff hU (f:=fun v => E a v+E b v)
    have w := sum_sdiff hU (f:=D)
    have rev : E b a=E a b := snagRev M sy r b a
    have uu : ∑ v ∈ U, (E a v+E b v)=2 := by simp [U,q,rev,e,e0 a ha,e0 b hb]
    have ww : ∑ v ∈ U, D v=D a+D b := by simp [U,q]
    rw [uu,sum_add_distrib (s:=T)] at u; rw [ww] at w
    unfold n D at *; omega
  let F (a b c : J) := E a b*(1-E b c-E c a)
  have lower (a : J) (ha : a ∈ T) (b : J) (hb : b ∈ T) : E a b*(30-n) ≤ 2*∑ c ∈ T, F a b c := by
    have y : ∑ c ∈ T, E c a = D a := sum_congr rfl (fun c _ => snagRev M sy r c a)
    simp only [F,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sz,y]
    rcases (show E a b=0 ∨ E a b=1 from snag01 M r a b) with w|w
    · rw [w]; simp
    have z := cost a b ha hb w; rw [w]; unfold D at *; omega
  have h := sum_le_sum (s:=T) (fun a ha => sum_le_sum (s:=T) (lower a ha))
  simp only [← sum_mul,← mul_sum] at h
  change n*(30-n) ≤ _ at h
  have upper (a : J) (ha : a ∈ T) (b : J) (hb : b ∈ T) (c : J) (hc : c ∈ T) :
      F a b c + F b c a + F c a b ≤ snag M a b c := by
    have sq (i : J) (hi : i ∈ T) : M r i*M r i=1 := by rcases sg r hr i hi with t|t <;> rw [t] <;> decide
    have t (i : J) (hi : i ∈ T) (j : J) (hj : j ∈ T) : M r i*M i j*M r j=1-2*E i j := by
      unfold E snag; rw [sy j r]
      rcases sg r hr i hi with l|l <;> rcases sg i hi j hj with m|m <;> rcases sg r hr j hj with p|p <;>
        rw [l,m,p] <;> decide
    have id : M a b*M b c*M c a=(1-2*E a b)*(1-2*E b c)*(1-2*E c a) := by
      rw [← t a ha b hb,← t b hb c hc,← t c hc a ha]
      calc
        _ = M a b*M b c*M c a*(M r a*M r a)*(M r b*M r b)*(M r c*M r c) := by rw [sq a ha,sq b hb,sq c hc]; ring
        _ = _ := by ring
    unfold F; rw [snag,id]
    have bin (i j) : E i j = 0 ∨ E i j = 1 := snag01 M r i j
    rcases bin a b with l|l <;> rcases bin b c with m|m <;> rcases bin c a with p|p <;> rw [l,m,p] <;> decide
  have v := sum_le_sum (s:=T) (fun a ha => sum_le_sum (s:=T) (fun b hb => sum_le_sum (s:=T) (upper a ha b hb)))
  simp only [sum_add_distrib] at v
  have l := sumSpin T (fun a b c => F b c a); rw [l,sumSpin T F] at v
  change n ≤ 7
  by_contra! bad
  nlinarith only [h,v,tot,mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ 16-n by omega)]

theorem thinSwitch (g : Good x) (d : N x 18=270) (s : sparse x) :
    ∃ r ∈ quiet x, (∑ a ∈ quiet x, ∑ b ∈ quiet x, snag (toneM x) r a b) ≤ 7 := by
  obtain ⟨a,k,n,_,b,m⟩ := solePair g d s
  have f := (frostBound a k).trans (frostTotal g m a k b)
  have t := triangle21 g d s.1 (by omega); have := cubicIdentity g
  exact mediumAnchor _ (quietSize x k) _ (by intro u v; unfold toneM; rw [clipRev]) (tonePM x)
    (by intro u _; norm_num [toneM,clipDiag]) (by omega)

end A25.EvenCase
