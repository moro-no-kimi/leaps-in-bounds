import LeapsInBounds.Proofs.A25.EdgeTotal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

noncomputable def funds (x : Code 54) := ∑ i, tollW x i
noncomputable def raised (x : Code 54) := ∑ i, tollW x i*H x i
lemma fundsRow (g : Good x) (i : I) :
    let j := mate x i
    let W := tollW x i+tollW x j
    let v := deg x 22 i+deg x 22 j
    let u := deg x 20 i+deg x 20 j
    let s := score x i+score x j
    2*v+u ≤ W ∧ 2*W+v ≤ 2*s ∧ 2*W+6*(deficit x i+deficit x j) ≤ 2*s+30*u+29*v ∧
      tollW x i*H x i+tollW x j*H x j ≤ 30*W-48*v-20*u := by
  dsimp only
  have h : H x i ≤ 30 := by have := seatsEq g i;have := (seatsBound g i).1;have := activeRange g;omega
  rcases matchCases x i with ⟨r,z⟩|e
  · have zero (d : ℤ) (p : 20 ≤ d) : deg x d i=0 := by
      apply sum_eq_zero;intro j _;unfold E;have := z j;split <;> omega
    have a := defPos4 g i;have b := deg_nn x 14 i
    have l := mul_le_mul_of_nonneg_left h (tollNN x i)
    rw [r,zero 20 (by decide),zero 22 (by decide),solo x z]
    have w : tollW x i ≤ deg x 14 i := by rw [tollW,ite_eq_left r];exact min_le_left _ _
    rw [mul_comm _ (30:ℤ)] at l;have := tollNN x i;omega
  generalize hj : mate x i=j at *
  have f := farIso g e;have z := farIso g (show 20 ≤ D x j i by rw [Dsymm];exact e)
  have := deg_nn x 20 i;have := deg_nn x 22 i;have := deg_nn x 24 i
  have := deg_nn x 20 j;have := deg_nn x 22 j;have := deg_nn x 24 j
  have y := degHere x i j;have a := degHere x j i;rw [Dsymm x j i] at a
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have := lengths g i j n;have := noLast g i j;have := farCharges g e;have := flatSum g i j
  have := deg_nn x 18 i;have := deg_nn x 18 j
  obtain ⟨u,v,_⟩ := tollMate g e
  rw [u,v];unfold deficit tollPair
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m <;> rw [m] at y a <;> split <;> omega

lemma fundsBounds (g : Good x) :
    2*N x 22+N x 20 ≤ funds x ∧ 2*funds x+N x 22 ≤ 2*S x ∧
    2*funds x+6*(270-N x 18) ≤ 2*S x+30*N x 20+29*N x 22 ∧
    raised x ≤ 30*funds x-48*N x 22-20*N x 20 := by
  have u := sum_le_sum (s:=univ) fun i _ => (fundsRow g i).1
  have v := sum_le_sum (s:=univ) fun i _ => (fundsRow g i).2.1
  have s := sum_le_sum (s:=univ) fun i _ => (fundsRow g i).2.2.1
  have h := sum_le_sum (s:=univ) fun i _ => (fundsRow g i).2.2.2
  rw [sum_add_distrib,← mul_sum,pairSum g,pairSum g,pairSum g] at u
  rw [sum_add_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g] at v
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    pairSum g,pairSum g,pairSum g,pairSum g,pairSum g,deficitSum4] at s
  rw [pairSum g (fun i => tollW x i*H x i),sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g] at h
  unfold raised funds N S at *;refine ⟨?_,?_,?_,?_⟩ <;> linarith only [u,v,s,h]

end A25.EvenCase