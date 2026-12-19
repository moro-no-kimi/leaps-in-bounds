import LeapsInBounds.Proofs.A25.EvenSnag4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma quietPulse (g : Good x) (m : missing x=0) (a : A x=36) (l : parityCount x=9)
    (i : I) (u : J) (hu : u ∈ quiet x) :
    pulse x i u=2*∑ v ∈ quiet x, tint x u v * X x i v := by
  have z (v : J) : liftR x u v*X x i v = 2*(if ev x v=0 then tint x u v*X x i v else 0) := by
    have h := neatCell g m u v; rw [(quietMem x u).mp hu] at h
    have t : liftR x u v = 2*tint x u v := by unfold tint; have := liftMod x u v; omega
    rcases classVal x v with p|p
    · rw [p,ite_eq_left rfl,t]; ring
    rw [p] at h; norm_num at h; simp [p,h]
  have t := lowCell x a l u; rw [(quietMem x u).mp hu] at t; norm_num at t
  unfold pulse quiet;rw [sum_filter];simp only [z,← mul_sum,t,sub_zero]

lemma variedPulse (g : Good x) (z : leanRoot x i) (l : parityCount x=9) (r : J) :
    ¬ (∀ b ∈ quiet x, pulse x i b=pulse x i r ∨ pulse x i b= -pulse x i r) := by
  intro same
  have d (b : J) (hb : b ∈ quiet x) : X x i b*signStar x i b=X x i r*signStar x i r := by
    have m := pulseSixteen g z b;have t := pulseSixteen g z r
    have := starPM g z.1 b;have := starPM g z.1 r;have := same b hb
    rcases Xpm x i b with u|u <;> rcases Xpm x i r with v|v <;> rw [u] at m ⊢ <;> rw [v] at t ⊢ <;> omega
  have y (b : J) : X x i b*signStar x i b=1 ∨ X x i b*signStar x i b= -1 := by
    rcases Xpm x i b with u|u <;> rcases starPM g z.1 b with v|v <;> rw [u,v] <;> decide
  let F (b : J) := 1+X x i r*signStar x i r*(X x i b*signStar x i b)
  have nn (b : J) : 0 ≤ F b := by unfold F;rcases y r with u|u <;> rcases y b with v|v <;> rw [u,v] <;> decide
  have t := sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ (quiet x)) fun b _ _ => nn b
  have q (b : J) (hb : b ∈ quiet x) : F b=2 := by unfold F;rw [d b hb];rcases y r with u|u <;> rw [u] <;> decide
  rw [sum_congr rfl q,sum_const,nsmul_eq_mul,quietSize x l] at t
  simp only [F,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  have e := sideRoot x z.1;unfold ip at e;rw [e] at t;have := y r;omega

end A25.EvenCase
