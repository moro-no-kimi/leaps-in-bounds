import LeapsInBounds.Proofs.A25.QuietPulse4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem quietSnags (g : Good x) (m : missing x=0) (a : A x=36) (l : parityCount x=9) :
    160 ≤ ∑ r ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, snag (tint x) r b c := by
  by_contra! low
  have sy (v w : J) : tint x v w=tint x w v := by unfold tint;rw [liftRev]
  have di (v : J) (_ : v ∈ quiet x) : tint x v v=1 := by norm_num [tint,liftR,resid,diagU,tdiag]
  obtain ⟨r,hr,s⟩ := smallAnchor _ (quietSize x l) _ sy (quietPM g m) di (by omega)
  obtain ⟨i,z⟩ := leanRootExists g
  have line (b : J) (hb : b ∈ quiet x) : (∑ c ∈ quiet x, tint x b c*X x i c)%4=0 := by
    have q := pulseSixteen g z b;rw [quietPulse g m a l i b hb] at q
    have := starPM g z.1 b;rcases Xpm x i b with t|t <;> rw [t] at q <;> omega
  have zero (b : J) (hb : b ∈ quiet x) : snag (tint x) r b b=0 := by
    unfold snag;rw [di b hb,sy b r];rcases quietPM g m r hr b hb with u|u <;> rw [u] <;> decide
  have none := evenGraph _ _ (snagRev _ sy r) (snag01 _ r) zero
    (fun b hb => snagEven _ _ _ sy (quietPM g m) (Xpm x i) line r b hr hb) s
  apply variedPulse g z l r
  intro b hb
  have e (c : J) (hc : c ∈ quiet x) : tint x b c*X x i c=tint x r b*(tint x r c*X x i c) := by
    have y := none b hb c hc;unfold snag at y;rw [sy c r] at y
    rcases quietPM g m r hr b hb with u|u <;> rcases quietPM g m r hr c hc with v|v <;>
      rcases quietPM g m b hb c hc with w|w <;> rw [u,v,w] at y <;> norm_num at y <;> rw [u,v,w] <;> norm_num
  rw [quietPulse g m a l i b hb,quietPulse g m a l i r hr,sum_congr rfl e,← mul_sum]
  rcases quietPM g m r hr b hb with u|u <;> rw [u] <;> omega

lemma cuspSix (x : Code 54) : 6 ∣ cyc (gap x) (gap x) (gap x) := by
  let F (a b c : I) := if a<b ∧ a<c then gap x a b*gap x b c*gap x c a else 0
  have t (a b c : I) : gap x a b*gap x b c*gap x c a=F a b c+F b c a+F c a b := by
    by_cases p : a=b
    · subst b;simp [F,gap]
    by_cases q : b=c
    · subst c;simp [F,gap]
    by_cases v : c=a
    · subst c;simp [F,gap]
    rcases lt_or_gt_of_ne p with r|r <;> rcases lt_or_gt_of_ne q with s|s <;> rcases lt_or_gt_of_ne v with t|t <;>
      simp [F,r,s,t,not_lt.mpr r.le,not_lt.mpr s.le,not_lt.mpr t.le]
    all_goals first | exact (lt_irrefl _ (lt_trans (lt_trans r s) t)).elim | exact (lt_irrefl _ (lt_trans (lt_trans t s) r)).elim | ring
  have spin (G : I → I → I → ℤ) : (∑ a, ∑ b, ∑ c, G b c a)=∑ a, ∑ b, ∑ c, G a b c := by
    rw [sum_comm];apply sum_congr rfl;intro b _;rw [sum_comm]
  have u : cyc (gap x) (gap x) (gap x)=3*∑ a, ∑ b, ∑ c, F a b c := by
    simp only [cyc,t,sum_add_distrib];have y := spin (fun a b c => F b c a);rw [y,spin F];ring
  have e : 2 ∣ ∑ i, cusp x i := dvd_sum fun i _ => Int.dvd_of_emod_eq_zero (cuspEven x i)
  rw [cuspSum] at e;omega

theorem ninePressure (g : Good x) (s : S x=30) (a : A x=36) :
    636 ≤ cyc (gap x) (gap x) (gap x) ∧ 190 ≤ N x 18 := by
  obtain ⟨k,y,v⟩ := topCuspGrid g (by omega)
  have l : parityCount x=9 := by omega
  rw [l,s] at v;norm_num at v
  have e := scoreEq g;norm_num at e
  have w := (burnBound g v a l).trans (burnTotal g a l (by omega))
  have := quietSnags g v a l;have := cubicIdentity g;have := cuspSix x
  have := pay22 g (by omega);have := cuspBound g (by omega);have := countEven x 18 (by decide);omega

end A25.EvenCase