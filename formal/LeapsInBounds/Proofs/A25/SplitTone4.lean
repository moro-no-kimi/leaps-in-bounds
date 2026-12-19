import LeapsInBounds.Proofs.A25.FrameCost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma cleanPulse (g : Good x) (z : leanRoot x i) (a : J) :
    pulse x i a= -4*(X x i a+3*signStar x i a+2*vec x (shell x i 16) a) := by
  have e (j : I) : gap x i j*X x j a=2*(if D x i j=16 then X x j a else 0)+
      3*(if D x i j=18 then X x j a else 0) := by
    by_cases n : i=j
    · subst j;norm_num [gap,Dself]
    have h : D x i j ≠ 14 := by intro r;have t := degHere x i j;rw [r,z.2.1] at t;omega
    have := z.2.2 j;have := lengths g i j n
    rcases (show D x i j=12 ∨ D x i j=16 ∨ D x i j=18 by omega) with y|y|y <;> norm_num [gap,n,y]
  rw [pulseEq g];unfold linX signStar Y vec shell
  simp only [sum_filter,e,sum_add_distrib,← mul_sum];ring
lemma pulseSixteen (g : Good x) (z : leanRoot x i) (a : J) :
    (pulse x i a-8*deg x 16 i)%16=4*(1-X x i a*signStar x i a) := by
  have m := vecParity x (shell x i 16) a;rw [shell_card] at m
  rw [cleanPulse g z]
  rcases Xpm x i a with u|u <;> rcases starPM g z.1 a with w|w <;> rw [u,w] <;> omega

def drift (x : Code 54) (a : J) := ∑ b, |2*liftR x a b-s x a*s x b|
lemma driftHit (g : Good x) (z : leanRoot x i) (a : J) (r : ev x a=1) (n : X x i a≠signStar x i a) :
    16 ≤ drift x a := by
  have p : s x a%4=2 := by rw [s_eq];unfold ev at r;omega
  have y : |2*pulse x i a-s x a*(H x i-2)| ≤ drift x a := by
    have e : 2*pulse x i a-s x a*(H x i-2)=∑ b, (2*liftR x a b-s x a*s x b)*X x i b := by
      unfold pulse H;rw [show ∀ k u v : ℤ, 2*(k-u)-u*(v-2)=2*k-u*v by intros;ring]
      simp only [mul_sum,← sum_sub_distrib];apply sum_congr rfl;intro b _;ring
    rw [e];apply (abs_sum_le_sum_abs _ _).trans;apply sum_le_sum;intro b _;rw [abs_mul]
    rcases Xpm x i b with h|h <;> simp [h]
  have t := pulseSixteen g z a
  have d : X x i a*signStar x i a= -1 := by
    have := starPM g z.1 a;rcases Xpm x i a with u|u <;> rw [u] <;> omega
  rw [d] at t;rw [(leanRootFacts g z).2.2.1] at y
  have u : (2*pulse x i a-s x a*(18-8*deg x 16 i-2))%32=16 := by
    obtain ⟨k,eq⟩ := (show 4 ∣ s x a-2 by omega)
    have m : s x a*(18-8*deg x 16 i-2) = 32*(1+2*k-k*deg x 16 i)-16*deg x 16 i := by
      rw [show s x a=4*k+2 by omega];ring
    rw [m];omega
  have := abs_le.mp y;omega

theorem driftTotal (g : Good x) : 16*(parityCount x-10) ≤ ∑ a, ev x a*drift x a := by
  obtain ⟨i,z⟩ := leanRootExists g
  have l (a : J) : 16*ev x a-8*(1+X x i a*signStar x i a) ≤ ev x a*drift x a := by
    have y : 0 ≤ drift x a := sum_nonneg fun _ _ => abs_nonneg _
    have := Xpm x i a;have := starPM g z.1 a
    by_cases t : ev x a=1 ∧ X x i a≠signStar x i a
    · have := driftHit g z a t.1 t.2;rw [t.1];rcases Xpm x i a with u|u <;> rw [u] <;> omega
    rcases classVal x a with v|v <;> rw [v] <;> rcases Xpm x i a with u|u <;> rw [u] <;> omega
  have t := sum_le_sum (s:=univ) fun a _ => l a
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  have e := sideRoot x z.1;unfold ip at e;rw [e] at t;unfold parityCount;omega

end A25.EvenCase