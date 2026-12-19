import LeapsInBounds.Proofs.A25.CashSeven4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma no238Seven (g : Good x) (k : parityCount x=7) (n : N x 18=238) : False := by
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have y := budget32 g;rw [k] at y;norm_num at y
  have := cash7 g k (T:=32) (C:=30) (by omega)
  have := cash7 g k (T:=19) (C:=6) (by omega)
  omega

def CashPlan (K L T C M P Q : ℤ) : Prop :=
    (K=9 ∧ L=30 ∧ T=850 ∧ C=894 ∧ M=962 ∧ P=52 ∧ Q=46) ∨
    (K=11 ∧ L=32 ∧ T=964 ∧ C=1004 ∧ M=1244 ∧ P=224 ∧ Q=156) ∨
    (K=13 ∧ L=30 ∧ T=1150 ∧ C=1194 ∧ M=1522 ∧ P=0 ∧ Q=0)
variable {K L T C M P Q : ℤ}
lemma cashScale22 (p : CashPlan K L T C M P Q) (b h f : ℤ) (hb : 5 ≤ b) (lo : -12 ≤ h)
    (hi : h ≤ 12) (u : f ≤ 3*(max 8 (b-6)+max 8 (b-6)))
    (y : b ≤ 14 → f ≤ 24+2*h) (small : b=5 → f ≤ 16+2*h ∧ h ≤ 8) :
    let w := tollPair b
    28*f+L*(w+w)+M ≤ (28*K+76+L)*b+(10*w*h-8*w^2+4*((2*w-1)*b)) := by
  dsimp only [tollPair];rw [ite_eq_right (show ¬b<4 by omega)]
  rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> omega
lemma cashFar22 (g : Good x) (p : CashPlan K L T C M P Q) (e : D x i j=22) :
    28*(fares x i+fares x j)+L*(tollW x i+tollW x j)+M ≤
    (28*K+76+L)*(deg x 14 i+deg x 14 j)+(tollG x i+tollG x j) := by
  have rev : D x j i=22 := by rw [Dsymm,e]
  have f : 20 ≤ D x i j := by omega
  have fr : 20 ≤ D x j i := by omega
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have u := (isoInfo g f).2.1 e;have v := (isoInfo g fr).2.1 rev
  have b := fiveMarks g e;have l := floorFar g i j;have h := flatSum g i j
  have t := sumFares g f;have r := activeSameBound x i j
  have z : fare x i j+fare x j i=max 8 (deg x 14 i+deg x 14 j-6)+max 8 (deg x 14 i+deg x 14 j-6) := by
    simp [fare,u.2,v.2,add_comm (deg x 14 i)]
  have q := t.trans (mul_le_mul_of_nonneg_right (show activeSame x i j ≤ 3 by omega)
      (show 0 ≤ fare x i j+fare x j i by rw [z];omega))
  rw [z] at q
  have y (a : deg x 14 i+deg x 14 j ≤ 14) :
      fares x i+fares x j=8*activeSame x i j+2*(H x i+H x j) := by
    have c := fareTilt g f 8 (by unfold fare;omega);have d := fareTilt g fr 8 (by unfold fare;omega)
    have sy : activeSame x j i=activeSame x i j := by unfold activeSame;simp [same,eq_comm]
    rw [sy] at d;omega
  have m := cashScale22 p _ (H x i+H x j) _ b (by omega) (by omega) q (by intro a;have := y a;omega) (by
    intro a;have := y (by omega);have := iso22H g e;have := iso22H g rev;have := activeMod x i j;omega)
  obtain ⟨a1,a2,a3⟩ := tollMate g f
  rw [a1,a2,a3,u.1,v.1,show 48-8*gap x i j=8 by simp [gap,n,e]]
  exact m

end A25.EvenCase
