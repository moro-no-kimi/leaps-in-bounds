import LeapsInBounds.Proofs.A25.CashCurve4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {K L T C M P Q : ℤ}
noncomputable def freshCost (x : Code 54) (i : I) : ℤ :=
  if mate x i=i then (if deficit x i ≤ 3 then deficit x i else 0) else 0
lemma cashSoloCost (g : Good x) (p : CashPlan (parityCount x) L T C M P Q) (z : ∀ j, D x i j<20) (r : mate x i=i) :
    28*cashes x i+L*tollW x i+200*freshCost x i ≤
    (28*parityCount x+76+L)*deg x 14 i+tollG x i+T*deficit x i := by
  have h := seatsBound g i;have l := seatsEq g i
  have v := cashSoloScale p (deg x 14 i) (deficit x i) (seats x i) (H x i) (deg_nn _ _ _) (defPos4 g i)
    (by unfold deficit;have := deg_nn x 18 i;omega) h.1 l (by omega)
  rw [tollG,r,show gap x i i=0 by simp [gap],mul_zero,zero_mul,mul_zero,add_zero,
    tollW,ite_eq_left r,freshCost,ite_eq_left r]
  exact le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cashBonus g z) (by decide : (0:ℤ) ≤ 28)) le_rfl) le_rfl) v
lemma cashPrices (g : Good x) (p : CashPlan (parityCount x) L T C M P Q) (i : I) :
    let j := mate x i
    28*(cashes x i+cashes x j)+L*(tollW x i+tollW x j)+C*deg x 20 i+M*deg x 22 i+P*crown x i+
    Q*(zen x i+zen x j)+200*(freshCost x i+freshCost x j) ≤
    (28*parityCount x+76+L)*(deg x 14 i+deg x 14 j)+(tollG x i+tollG x j)+T*slackV x i := by
  dsimp only
  rcases matchCases x i with ⟨r,z⟩|e
  · obtain ⟨a,b,c⟩ := slackSolo z r
    simp only [a,b,c,crown,zen,r,Dself,show ¬ (0:ℤ)=20 by decide,false_and,ite_false]
    linarith only [cashSoloCost g p z r]
  generalize hj : mate x i=j at *
  have rev : 20 ≤ D x j i := by rw [Dsymm];exact e
  have n : j≠i := by rintro rfl;rw [Dself] at e;omega
  simp only [cashTwin g e,cashTwin g rev,crown,zen,freshCost,hj,matchEq g rev,ite_eq_right n,ite_eq_right n.symm,Dsymm x j i]
  rcases farKind g e with v|v
  · obtain ⟨a,b,c⟩ := slack20 g v
    simp only [a,b,c,v,true_and,mul_zero,mul_one,add_zero]
    exact cashFar20 g p v
  obtain ⟨a,b,c⟩ := slack22 g v
  simp only [a,b,c,v,show ¬ (22:ℤ)=20 by decide,false_and,ite_false,mul_zero,mul_one,add_zero]
  exact cashFar22 g p v

end A25.EvenCase
