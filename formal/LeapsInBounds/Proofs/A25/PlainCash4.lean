import LeapsInBounds.Proofs.A25.SlimResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma plainRow (g : Good x) {K T : ℤ} (k : parityCount x=K)
    (p : (K=7 ∧ T=16) ∨ (K=9 ∧ T=16) ∨ (K=11 ∧ (T=18 ∨ T=16 ∧ Slack x≤8)) ∨ (K=13 ∧ T=21)) (i : I) :
    cashes x i+cashes x (mate x i)+(10*K-40)*crown x i+(10*K-34)*deg x 22 i ≤
    (2*K)*(deg x 14 i+deg x 14 (mate x i))+T*slackV x i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have u := cashBonus g z;have l := slackSolo z r;have h := (seatsBound g i).1
    have t := mul_le_mul_of_nonneg_right h (mul_nonneg (show (0:ℤ) ≤ 2 by decide) (deg_nn x 14 i))
    rw [k] at t u;rw [r];have := defPos4 g i;have := slackLe g i;unfold prize at u
    simp only [crown,r,Dself,show ¬(0:ℤ)=20 by decide,false_and,ite_false]
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,s⟩⟩|⟨rfl,rfl⟩ <;> split_ifs at u <;> omega
  generalize hj : mate x i=j at *
  rw [crown,hj,cashTwin g e,cashTwin g (show 20 ≤ D x j i by rw [Dsymm];exact e)]
  rcases farKind g e with v|v
  swap
  · obtain ⟨a,b,c⟩ := slack22 g v;simp only [a,c,v,show ¬(22:ℤ)=20 by decide,false_and,ite_false,mul_zero,mul_one,add_zero]
    have := longFare14 g v;have := fiveMarks g v
    rcases p with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have r := sumFares g e
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  have := deg_nn x 14 i;have := deg_nn x 14 j;have := deg_nn x 18 i;have := deg_nn x 18 j
  have := slack20 g v;have := fiveTips20 g v;have := (biasedFar g v).1
  have := (biasedFar g (show D x j i=20 by rw [Dsymm,v])).1
  have a := fivePrice g v
  have b : deg x 18 i+deg x 18 j=3 → deg x 14 i+deg x 14 j=0 → fares x i+fares x j ≤ 32 := by
    intro d y;have := (paidTiny g v (by omega) (by omega)).2 d y;omega
  rw [v] at l;unfold fare at l
  simp only [v,true_and,(slack20 g v).2.2,mul_zero,add_zero]
  have u : T*slackV x i ≥ 16*slackV x i := mul_le_mul_of_nonneg_right (by omega) (slackRow g i).1
  have y : 14*(deg x 14 i+deg x 14 j)+((10*K-40)-30)*(if deg x 18 i+deg x 18 j=5 then 1 else 0) ≤
      2*K*(deg x 14 i+deg x 14 j) := by
    split <;> rcases p with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have hh : fares x i+fares x j+30*(if deg x 18 i+deg x 18 j=5 then 1 else 0) ≤
      14*(deg x 14 i+deg x 14 j)+16*slackV x i := by split_ifs at l ⊢ <;> omega
  linarith only [hh,y,u]
lemma plain (g : Good x) {K T : ℤ} (k : parityCount x=K)
    (p : (K=7 ∧ T=16) ∨ (K=9 ∧ T=16) ∨ (K=11 ∧ (T=18 ∨ T=16 ∧ Slack x≤8)) ∨ (K=13 ∧ T=21)) :
    64*K+(10*K-40)*circ x+(10*K-34)*N x 22 ≤ 4*K*N x 14+T*Slack x := by
  have h := sum_le_sum (s:=univ) fun i _ => plainRow g k p i
  rw [sum_add_distrib,sum_add_distrib,pairSum g,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,pairSum g,← mul_sum] at h
  have t := cashTotal g;rw [k] at t
  change 2*(∑ i : I, cashes x i)+(10*K-40)*circ x+(10*K-34)*N x 22 ≤ (2*K)*(2*N x 14)+T*Slack x at h;linarith only [h,t]

end A25.EvenCase