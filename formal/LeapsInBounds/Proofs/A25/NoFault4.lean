import LeapsInBounds.Proofs.A25.FaultEnergy4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma squareGap (v a : ℤ) (ha : 0 ≤ a) (h : a^2<v^2) (y : v^2<(a+1)^2) : False := by
  by_cases t : v≤a
  · by_cases w : -a≤v
    · nlinarith only [h,mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ a+v by omega)]
    have : v ≤ -a-1 := by omega
    nlinarith
  have : a+1≤v := by omega
  nlinarith

lemma faultArith (k c q u v r : ℤ) (a : 0 ≤ c) (b : c ≤ 3) (m : q%4=0) (e : r=0 ∨ r=2)
    (t : 18-8*c=2*u-4*r)
    (l : -4*(115-7*(15+2*c)+4*0)=2*((u-1)*u+v^2+4+2*r-2*r^2))
    (n : 16*((15+2*c)^2-50*(15+2*c)+745+32*0-4*q)=4*(k*(u-1)^2+(25-k)*v^2+4*(u+1)*(2-r))) : False := by
  have sn := sq_nonneg v
  have eu : u=9-4*c+2*r := by omega
  rw [eu] at l n
  rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl <;> norm_num at l n <;> try omega
  · apply squareGap v 5 (by decide) <;> norm_num <;> omega
  · have w : v^2=16 := by omega
    rw [w] at n;omega
  · apply squareGap v 6 (by decide) <;> norm_num <;> omega
  have w : v^2=64 := by omega
  rw [w] at n;omega

theorem noFault (g : Good x) (a b : J) (f h : J → ℤ) : ¬ OneFault x a b f h := by
  intro p
  obtain ⟨i,z,d⟩ := faultCell g p
  obtain ⟨s,c,H1,l1⟩ := leanRootFacts g z
  have aa := faultH p i;rw [H1] at aa
  obtain ⟨m,n⟩ := pulseEnergy g i
  rw [s,l1,faultLinear p] at m
  rw [s,l1,faultSquare p] at n
  have sides (w : J) (e : f w=1 ∨ f w= -1) : f w*X x i w=1 ∨ f w*X x i w= -1 := by
    rcases e with e|e <;> rcases Xpm x i w with y|y <;> rw [e,y] <;> decide
  exact faultArith (ip f f) _ _ _ (ip (X x i) h) _ (deg_nn x 16 i) c (leanRootMod g z).1
    (by have := sides a p.left;have := sides b p.right;omega) aa m.symm n.symm

end A25.EvenCase
