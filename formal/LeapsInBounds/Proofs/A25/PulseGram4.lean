import LeapsInBounds.Proofs.A25.WingResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma pulseEq (g : Good x) (i : I) (a : J) :
    pulse x i a= -4*(7*X x i a+linX x (gap x i) a) := by
  have t0 : (∑ v, t x a v * X x i v) = ∑ u, dot x i u * X x u a := by
    simp only [t,dot,sum_mul];rw [sum_comm];apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _;ring
  have l (v : J) : liftR x a v*X x i v=t x a v*X x i v - if a=v then 52*X x i a else 0 := by
    unfold liftR diagU resid;split
    · subst v;ring
    ring
  have e (u : I) : dot x i u*X x u a=X x u a+(if i=u then 24*X x i a else 0)-4*(gap x i u*X x u a) := by
    rw [gapLine g];unfold diagU;split
    · subst u;ring
    ring
  unfold pulse linX s;simp only [l,sum_sub_distrib,t0,e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum];ring
lemma pulseResidue (g : Good x) (i : I) (a : J) : (pulse x i a+4*(7+weightP x i))%8=0 := by
  have p (v : I) (_ : v ∈ univ) : (2:ℤ) ∣ gap x i v*X x v a-gap x i v := by
    rcases Xpm x v a with h|h <;> rw [h] <;> omega
  have y := Finset.dvd_sum p;rw [sum_sub_distrib] at y
  rw [pulseEq g];unfold linX weightP;rcases Xpm x i a with h|h <;> rw [h] <;> omega
lemma pulseCross (g : Good x) (i : I) : ip (X x i) (linX x (gap x i)) =
    weightP x i - 4*(2*weightP x i+15-score x i) := by
  have e (v : I) : gap x i v*dot x i v=gap x i v-4*gap x i v^2 := by
    by_cases t : i=v
    · subst v;simp [gap]
    rw [gapLine g];unfold diagU;rw [ite_eq_right t];ring
  unfold ip;rw [linDot];simp only [e,sum_sub_distrib,← mul_sum,(weightEq g i).2];rfl
/-- Exact row-level link between the column lift, star score, and rooted triangles. -/
theorem pulseEnergy (g : Good x) (i : I) :
    ip (X x i) (pulse x i)= -4*(115-7*weightP x i+4*score x i) ∧
    ip (pulse x i) (pulse x i)=16*((weightP x i)^2-50*weightP x i+745+32*score x i-4*cusp x i) := by
  have h := linNorm g (gap x i);rw [(weightEq g i).2] at h
  have c := pulseCross g i
  have m (a : J) : pulse x i a*pulse x i a=16*(49+14*(X x i a*linX x (gap x i) a)+linX x (gap x i) a^2) := by
    rw [pulseEq g];nlinarith only [Xsq x i a]
  have n (a : J) : X x i a*pulse x i a= -4*(7+X x i a*linX x (gap x i) a) := by
    rw [pulseEq g];nlinarith only [Xsq x i a]
  unfold ip at c;unfold ip cusp
  simp only [n,m,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold weightP at *;constructor <;> linarith only [c,h]

end A25.EvenCase
