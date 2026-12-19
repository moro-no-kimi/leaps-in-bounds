import LeapsInBounds.Proofs.A25.MildCurve4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {K L T C M P Q : ℤ}
lemma mildSoloCost (g : Good x) (s : Slack x ≤ 6) (p : MildPlan (parityCount x) L T C M P Q) (z : ∀ j, D x i j<20) (r : mate x i=i) :
    28*cashes x i+L*tollW x i ≤
    (28*parityCount x+76+L)*deg x 14 i+tollG x i+T*deficit x i := by
  have h := seatsBound g i;have l := seatsEq g i
  have v := mildSoloScale p (deg x 14 i) (deficit x i) (seats x i) (H x i) (deg_nn _ _ _) (defPos4 g i)
    (by have := slackLe g i;have := slackSolo z r;omega) h.1 l (by omega)
  rw [tollG,r,show gap x i i=0 by simp [gap],mul_zero,zero_mul,mul_zero,add_zero,
    tollW,ite_eq_left r]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (cashBonus g z) (by decide : (0:ℤ) ≤ 28)) le_rfl) v
lemma mildPrices (g : Good x) (s : Slack x ≤ 6) (p : MildPlan (parityCount x) L T C M P Q) (i : I) :
    let j := mate x i
    28*(cashes x i+cashes x j)+L*(tollW x i+tollW x j)+C*deg x 20 i+M*deg x 22 i+P*crown x i+
    Q*(zen x i+zen x j) ≤
    (28*parityCount x+76+L)*(deg x 14 i+deg x 14 j)+(tollG x i+tollG x j)+T*slackV x i := by
  dsimp only
  rcases matchCases x i with ⟨r,z⟩|e
  · obtain ⟨a,b,c⟩ := slackSolo z r
    simp only [a,b,c,crown,zen,r,Dself,show ¬ (0:ℤ)=20 by decide,false_and,ite_false]
    linarith only [mildSoloCost g s p z r]
  generalize hj : mate x i=j at *
  have rev : 20 ≤ D x j i := by rw [Dsymm];exact e
  have n : j≠i := by rintro rfl;rw [Dself] at e;omega
  simp only [cashTwin g e,cashTwin g rev,crown,zen,hj,matchEq g rev,Dsymm x j i]
  rcases farKind g e with v|v
  · obtain ⟨a,b,c⟩ := slack20 g v
    simp only [a,b,c,v,true_and,mul_zero,mul_one,add_zero]
    exact mildFar20 g p s v
  obtain ⟨a,b,c⟩ := slack22 g v
  simp only [a,b,c,v,show ¬ (22:ℤ)=20 by decide,false_and,ite_false,mul_zero,mul_one,add_zero]
  rcases p with h|h
  · exact cashFar22 g (T:=850) (C:=894) (P:=52) (Q:=46) (by unfold CashPlan;omega) v
  · exact cashFar22 g (T:=964) (C:=1004) (P:=224) (Q:=156) (by unfold CashPlan;omega) v
theorem mildPressure (g : Good x) (s : Slack x ≤ 6) (p : MildPlan (parityCount x) L T C M P Q) :
    1592*parityCount x+2*funds x*(L-funds x)+C*N x 20+M*N x 22+P*circ x+
      2*Q*(∑ i, zen x i) ≤
      2*(28*parityCount x+76+L)*N x 14+T*Slack x := by
  have h := sum_le_sum (s:=univ) fun i _ => mildPrices g s p i
  simp only [sum_add_distrib,← mul_sum] at h
  have m (f : I → ℤ) : (∑ i, f (mate x i))=∑ i, f i := by have := pairSum g f;rw [sum_add_distrib,two_mul] at this;exact add_left_cancel this
  rw [m (cashes x),m (tollW x),m (zen x),m (deg x 14),m (tollG x)] at h
  change 28*((∑ i, cashes x i)+∑ i, cashes x i)+L*(funds x+funds x)+C*N x 20+M*N x 22+P*circ x+
      Q*((∑ i, zen x i)+∑ i, zen x i) ≤
      (28*parityCount x+76+L)*(N x 14+N x 14)+((∑ i, tollG x i)+∑ i, tollG x i)+T*Slack x at h
  linarith only [h,cashTotal g,rayBound g 5,flatGrid g]
theorem mildLower (g : Good x) (s : Slack x ≤ 6) (p : MildPlan (parityCount x) L T C M P Q) (l : S x ≤ L) :
    1592*parityCount x+C*N x 20+M*N x 22+P*circ x+
      2*Q*(∑ i, zen x i) ≤
      2*(28*parityCount x+76+L)*N x 14+T*Slack x := by
  have a := fundsBounds g
  have b : 0 ≤ N x 22 := sum_nonneg fun i _ => deg_nn x 22 i
  have c : 0 ≤ N x 20 := sum_nonneg fun i _ => deg_nn x 20 i
  have h := fundsFloor (funds x) L 0 (by omega) (by omega)
  linarith only [mildPressure g s p,h]

end A25.EvenCase
