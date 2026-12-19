import LeapsInBounds.Proofs.A25.TiltFar4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma tightSolo (g : Good x) (h : N x 18=230) (z : ∀ j, D x i j<20) (r : mate x i=i) :
    deficit x i=0 ∧ (deg x 14 i=0 ∨ (deg x 14 i=1 ∧ H x i=14)) := by
  have l := tightCost g h i;rw [jointWaste,r,waste,solo x z] at l
  have k := (rate230 g).2 h;have p := seatsBound g i;have := defPos4 g i;have := deg_nn x 14 i
  have y (v : ℤ) (t : seats x i ≤ v) : fares x i ≤ v*(2*deg x 14 i+2*deficit x i)+6*deficit x i :=
    (fareSolo g z).trans (add_le_add (mul_le_mul_of_nonneg_right t (by omega)) le_rfl)
  have := seatsEq g i
  by_cases t : seats x i ≤ 7
  · have := y 7 t;omega
  have := y 9 (by omega);omega

noncomputable def tiltW (x : Code 54) (i : I) : ℤ := if mate x i=i then deg x 14 i else 2
noncomputable def tiltGain (x : Code 54) (i : I) := 10*tiltW x i*H x i-24*tiltW x i^2+
    4*(tiltW x i*gap x i (mate x i)*tiltW x (mate x i))-52*tiltW x i
lemma tiltPay (g : Good x) (h : N x 18=230) (i : I) :
    let j := mate x i
    tiltW x i+tiltW x j ≤ score x i+score x j ∧
    5*(score x i+score x j) ≤ 5*(tiltW x i+tiltW x j)+(deficit x i+deficit x j) ∧
    64*(score x i+score x j)-40*(deficit x i+deficit x j) ≤ tiltGain x i+tiltGain x j := by
  dsimp only;rcases matchCases x i with ⟨r,z⟩|e
  · obtain ⟨d,b⟩ := tightSolo g h z r
    simp only [r,tiltGain,tiltW,ite_true,solo x z,d,show gap x i i=0 by simp [gap]]
    rcases b with m|⟨m,n⟩ <;> rw [m] <;> norm_num;omega
  have n : mate x i ≠ i := by intro z;rw [z,Dself] at e;omega
  have v := tightFar g h e
  unfold tiltGain tiltW;rw [invM g,ite_eq_right n,ite_eq_right n.symm,gapRev x (mate x i) i]
  norm_num;omega

end A25.EvenCase