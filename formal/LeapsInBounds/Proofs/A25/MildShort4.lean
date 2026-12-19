import LeapsInBounds.Proofs.A25.BlueLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def MildPlan (K L T C M P Q : ℤ) : Prop :=
    (K=9 ∧ L=30 ∧ T=425 ∧ C=90 ∧ M=962 ∧ P=0 ∧ Q=0) ∨
    (K=11 ∧ L=32 ∧ T=490 ∧ C=212 ∧ M=1244 ∧ P=0 ∧ Q=0)
variable {K L T C M P Q : ℤ}
lemma mildScale20 (p : MildPlan K L T C M P Q) (d e b h f : ℤ) (ds : 2 ≤ d+e) (hd : 0 ≤ d) (_he : 0 ≤ e)
    (hb : 0 ≤ b) (ht : d+e ≤ 5) (l : d+e=5 → 5 ≤ b ∧ 40-4*b ≤ h)
    (r : 4 ≤ d+e → 0 < d ∧ 0 < e) (y : d+e=4 → 12-4*b ≤ h)
    (lo : -20 ≤ h) (y0 : 1 ≤ d+e → d+e ≤ 3 → b ≤ 3 → f ≤ 20+h)
    (y1 : d+e=3 → b=0 → f ≤ 16+h ∧ h ≤ 16)
    (u : f ≤ 5*(max (if d=0 then 8 else 0) (d+e+b-6)+max (if e=0 then 8 else 0) (d+e+b-6))) :
    let s := 14-3*(d+e)+b
    let w := tollPair s
    28*f+L*(w+w)+C+P*(if d+e=5 then 1 else 0)+Q*((if d=0 then 1 else 0)+(if e=0 then 1 else 0)) ≤
      (28*K+76+L)*b+(10*w*h-16*w^2+4*((2*w-1)*b))+T*(5-(d+e)) := by
  dsimp only [tollPair]
  by_cases v : 4 ≤ d+e
  · rw [ite_eq_right (show d≠0 by omega),ite_eq_right (show e≠0 by omega)] at u ⊢
    rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> split_ifs <;> omega
  rw [ite_eq_right (show ¬14-3*(d+e)+b<4 by omega),ite_eq_right (show d+e≠5 by omega)]
  rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> split_ifs at u ⊢ <;> omega
lemma mildFar20 (g : Good x) (p : MildPlan K L T C M P Q) (s : Slack x ≤ 6) (e : D x i j=20) :
    28*(fares x i+fares x j)+L*(tollW x i+tollW x j)+C+P*(if deg x 18 i+deg x 18 j=5 then 1 else 0)+
      Q*((if deg x 18 i=0 then 1 else 0)+(if deg x 18 j=0 then 1 else 0)) ≤
    (28*K+76+L)*(deg x 14 i+deg x 14 j)+(tollG x i+tollG x j)+T*(5-(deg x 18 i+deg x 18 j)) := by
  have rev : D x j i=20 := by rw [Dsymm,e]
  have f : 20 ≤ D x i j := by omega
  have fr : 20 ≤ D x j i := by omega
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have u := (isoInfo g f).1 e;have v := (isoInfo g fr).1 rev
  norm_num at u v
  have lo := floorFar g i j;have r := sumFares g f
  have pn : 0 ≤ fare x i j+fare x j i := by unfold fare;split_ifs <;> omega
  have l := r.trans (mul_le_mul_of_nonneg_right (activeSameBound x i j) pn)
  have := (farCharges g f).2.1 e;have := (biasedFar g e).1;have := (biasedFar g rev).1
  have a := mildScale20 p (deg x 18 i) (deg x 18 j) (deg x 14 i+deg x 14 j) (H x i+H x j) (fares x i+fares x j)
      (by have := slackPair g e;omega) (deg_nn _ _ _) (deg_nn _ _ _) (add_nonneg (deg_nn _ _ _) (deg_nn _ _ _)) (fiveTips20 g e)
      (by intro d;have := sharp20 g e d;omega) (by omega) (by intro d;have := fourAt20 g e d;omega) (by omega)
      (by intro d l y;have := (paidTiny g e ⟨d,l⟩ y).1;omega)
      (by intro d y;have := (paidTiny g e (by omega) (by omega)).2 d y;omega)
  rw [e] at l;unfold fare at l
  have m := a (by convert l using 2 <;> ring_nf)
  obtain ⟨a1,a2,a3⟩ := tollMate g f
  rw [a1,a2,a3,show score x i+score x j=14-3*(deg x 18 i+deg x 18 j)+(deg x 14 i+deg x 14 j) by omega,
    show 48-8*gap x i j=16 by simp [gap,n,e]]
  exact m

end A25.EvenCase