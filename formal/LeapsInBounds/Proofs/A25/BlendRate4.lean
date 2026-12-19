import LeapsInBounds.Proofs.A25.BlendFar4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma blendGrid (g : Good x) (s : 26 ≤ S x) :
    (parityCount x=9 ∨ parityCount x=11 ∨ parityCount x=13) ∧ (A x=4*parityCount x ∨ (S x=26 ∧ parityCount x=11 ∧ A x=60)) ∧
    missing x=256-8*S x-4*(parityCount x-11)^2-3*(A x-4*parityCount x) := by
  obtain ⟨a,b,c⟩ := parityGrid g
  have e := scoreEq g;norm_num at e
  have l : missing x+3*(A x-4*parityCount x)+4*(parityCount x-11)^2=256-8*S x := by
    unfold missing;linarith only [e]
  have := sq_nonneg (parityCount x-11)
  have k : 8 ≤ parityCount x ∧ parityCount x ≤ 14 := by
    constructor <;> by_contra! t
    · nlinarith only [a,c,l,t,s,sq_nonneg (7-parityCount x)]
    nlinarith only [a,c,l,t,s,sq_nonneg (parityCount x-15)]
  have r := (parity54 g).1
  have pos : parityCount x ≠ 11 → 0 < (parityCount x-11)^2 := fun n => sq_pos_of_ne_zero (sub_ne_zero.mpr n)
  omega
theorem blendMiddle (g : Good x) (s : S x=26 ∨ S x=28 ∨ S x=30) : 196 ≤ N x 18 := by
  obtain ⟨k,a,m⟩ := blendGrid g (by omega)
  have t := (parityGrid g).1
  have l := nearTrace g (by have := sq_nonneg (parityCount x-11);omega) 16 (by omega) (by omega)
  have e := scoreEq g;norm_num at e
  have := cubicIdentity g;have := blendPrice g (by omega)
  have nn : 1729+8*S x ≤ spreadSum x-20*A x+1944 := by
    have r := (noNegativeTotal g).2.2.2.2
    have z (i : I) : (H x i-2)*(H x i-18)=H x i^2-20*H x i+36 := by ring
    simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
    unfold spreadSum;omega
  have z : A x=36 → 1872 ≤ spreadSum x+B x := by
    intro t;have r := highSpread g (by omega);rw [t] at r;omega
  have q9 : S x=30 → A x=36 → 636 ≤ cyc (gap x) (gap x) (gap x) := fun u v => (ninePressure g u v).1
  have := cuspSix x;have := countEven x 18 (by decide)
  have z44 : A x=44 → 2080 ≤ spreadSum x+B x := by
    intro t;have r := highSpread g (by omega);rw [t] at r;omega
  rcases a with a|⟨s0,k0,a0⟩
  · rw [a] at m
    rcases k with k|k|k <;> rcases s with s|s|s <;> rw [k,s] at m <;> norm_num at m <;>
      rw [k,m] at l <;> norm_num at l <;> omega
  rw [k0,s0,a0] at m;norm_num at m;rw [k0,m] at l;norm_num at l;omega

theorem rate196 (g : Good x) : 196 ≤ N x 18 := by
  have s := scoreFloor g;have := (parity54 g).2;have := straightRate g
  rcases (show S x ≤ 24 ∨ (S x=26 ∨ S x=28 ∨ S x=30) ∨ S x=32 by omega) with y|y|y
  · omega
  · exact blendMiddle g y
  obtain ⟨a,b⟩ := s.2 y
  have := spinTrace g a b;have := cubicIdentity g;have := blendPrice g (by omega);have := countEven x 18 (by decide);omega

end A25.EvenCase