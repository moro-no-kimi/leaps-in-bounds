import LeapsInBounds.Proofs.A25.EdgeTwenty4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {K L R Z : ℤ}
lemma scale22 (p : TariffPlan K L R Z) (b h f : ℤ) (hb : 5 ≤ b) (lo : -12 ≤ h)
    (hi : h ≤ 12) (u : f ≤ 3*(max 8 (b-6)+max 8 (b-6)))
    (y : b ≤ 14 → f ≤ 24+2*h) (small : b=5 → f ≤ 16+2*h ∧ h ≤ 8) :
    let w := tollPair b
    28*f+R*10+L*(w+w) ≤ (28*K+76+L)*b+(10*w*h-8*w^2+4*((2*w-1)*b))+Z*2 := by
  dsimp only [tollPair];rw [ite_eq_right (show ¬b<4 by omega)]
  rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega

lemma tollMate (g : Good x) (e : 20 ≤ D x i j) :
    let w := tollPair (score x i+score x j)
    tollW x i=w ∧ tollW x j=w ∧
    tollG x i+tollG x j=10*w*(H x i+H x j)-(48-8*gap x i j)*w^2+4*((2*w-1)*(deg x 14 i+deg x 14 j)) := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have m := matchEq g e;have u := matchEq g (show 20 ≤ D x j i by rw [Dsymm];exact e)
  have a : tollW x i=tollPair (score x i+score x j) := by rw [tollW,m,ite_eq_right n.symm];rfl
  have b : tollW x j=tollPair (score x i+score x j) := by rw [tollW,u,ite_eq_right n,add_comm (score x j)];rfl
  refine ⟨a,b,?_⟩
  unfold tollG;rw [m,u,a,b,gapRev x j i];ring

lemma tollFar22 (g : Good x) (p : TariffPlan K L R Z) (e : D x i j=22) :
    28*(fares x i+fares x j)+R*(deficit x i+deficit x j)+L*(tollW x i+tollW x j) ≤
    (28*K+76+L)*(score x i+score x j)+(tollG x i+tollG x j)+Z*(deg x 22 i+deg x 22 j) := by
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
  have m := scale22 p _ (H x i+H x j) _ b (by omega) (by omega) q (by intro a;have := y a;omega) (by
    intro a;have := y (by omega);have := iso22H g e;have := iso22H g rev;have := activeMod x i j;omega)
  have d : deg x 22 i+deg x 22 j=2 := by
    have a := degHere x i j;rw [e] at a;have c := degHere x j i;rw [rev] at c
    have := (farIso g f).1;have := (farIso g fr).1
    have := deg_nn x 20 i;have := deg_nn x 24 i;have := deg_nn x 20 j;have := deg_nn x 24 j;omega
  obtain ⟨a1,a2,a3⟩ := tollMate g f
  rw [a1,a2,a3,u.1,v.1,d,show deficit x i+deficit x j=10 by unfold deficit;omega,
    show 48-8*gap x i j=8 by simp [gap,n,e]]
  exact m

end A25.EvenCase