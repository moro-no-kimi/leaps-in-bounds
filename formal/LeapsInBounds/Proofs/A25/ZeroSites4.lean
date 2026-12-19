import LeapsInBounds.Proofs.A25.NoFault4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def zeroSites (x : Code 54) := univ.filter fun a => s x a=0
lemma zeroBudget (g : Good x) :
    272+8*S x+4*(parityCount x-17)^2+missing x ≤ 48*((zeroSites x).card:ℤ) := by
  have row (a : J) : 16-12*ev x a ≤ s x a^2+16*(if s x a=0 then (1:ℤ) else 0) := by
    have v := a_small54 x a
    split
    · have := classVal x a;omega
    rename_i n
    rcases classVal x a with h|h
    · have m : s x a % 4 = 0 := by rw [s_eq];unfold ev at h;omega
      rcases (show s x a ≤ -4 ∨ 4 ≤ s x a by omega) with u|u <;> nlinarith
    omega
  have t := sum_le_sum (s:=univ) fun a _ => row a
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,sum_boole] at t
  change 25*16-12*parityCount x ≤ A x +16*((zeroSites x).card:ℤ) at t
  have q := scoreEq g;norm_num at q
  unfold missing;nlinarith only [t,q]
lemma zeroSix (g : Good x) : 6 ≤ (zeroSites x).card := by
  have n := (lossSize x 0 0).1
  have v := (sum_nonneg (s:=univ) (fun b _ => (lossSize x 0 b).1)).trans (lossRow g 0)
  have := (noNegativeTotal g).1;have := zeroBudget g;have := sq_nonneg (parityCount x-17);omega

lemma rootLift (g : Good x) (z : leanRoot x i) :
    (∑ a, X x i a*(∑ b, liftR x a b*X x i b)) = -22+48*deg x 16 i ∧
    ∀ a, ((∑ b, liftR x a b*X x i b)-s x a)%8=0 := by
  obtain ⟨s0,_,h,l⟩ := leanRootFacts g z
  have p := (pulseEnergy g i).1
  rw [s0,l] at p
  unfold ip pulse at p; simp only [mul_sub,sum_sub_distrib] at p
  unfold H at h
  refine ⟨by linarith only [h,p],fun a => ?_⟩
  have t := pulseResidue g i a;rw [l] at t;unfold pulse at t;omega

end A25.EvenCase
