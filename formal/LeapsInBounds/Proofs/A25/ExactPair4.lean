import LeapsInBounds.Proofs.A25.SavedCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma exactLoad (g : Good x) (n : N x 18=260) (v : I) :
    5*(deg x 20 v+deg x 20 (mate x v)) = 2*(deficit x v+deficit x (mate x v)) := by
  let f (i : I) := 2*(deficit x i+deficit x (mate x i))-5*(deg x 20 i+deg x 20 (mate x i))
  have p (i : I) (_ : i ∈ univ) : 0 ≤ f i := by
    have := (middleBill g i).1;have := deg_nn x 22 i;have := deg_nn x 22 (mate x i);unfold f;omega
  have h := single_le_sum p (mem_univ v)
  unfold f at h;rw [sum_sub_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g,deficitSum4] at h
  have z : (∑ i, deg x 20 i)=4 := (at260 g n).1
  have r := p v (mem_univ v);unfold f at r;omega

lemma exactPair (g : Good x) (n : N x 18=260) (e : D x i j=20) :
    deg x 18 i+deg x 18 j=5 ∧ 2 ≤ deg x 18 i ∧ deg x 18 i ≤ 3 ∧
    5 ≤ deg x 14 i+deg x 14 j ∧ 40-4*(deg x 14 i+deg x 14 j) ≤ H x i+H x j := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have t := exactLoad g n i;rw [matchEq g e.ge] at t;unfold deficit at t
  have a := degHere x i j;have b := degHere x j i;rw [e] at a;rw [f] at b
  have : deg x 20 i=1 := by have := (farIso g e.ge).1;have := deg_nn x 22 i;have := deg_nn x 24 i;omega
  have : deg x 20 j=1 := by have := (farIso g f.ge).1;have := deg_nn x 22 j;have := deg_nn x 24 j;omega
  have := fiveTips20 g e;have d : deg x 18 i+deg x 18 j=5 := by omega
  have := (biasedFar g e).1;have := (biasedFar g f).1
  have := sharp20 g e d;have := flatSum g i j;have v := (isoInfo g e.ge).1 e;have z := (isoInfo g f.ge).1 f
  norm_num at v z;omega
lemma exactRow (g : Good x) (n : N x 18=260) (i : I) :
    residualD x i=0 ∧ tired x i=deg x 20 i ∧ (deg x 18 i=5 ∨ ∃ j, D x i j=20) := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have t := exactLoad g n i;rw [r] at t
    have h : deg x 20 i=0 := sum_eq_zero fun j _ => ite_eq_right (ne_of_lt (z j))
    unfold residualD tired;unfold deficit at t;split_ifs <;> omega
  have h : D x i (mate x i)=20 := by
    have := noLast g i (mate x i);have q := at260 g n
    have y := single_le_sum (f:=deg x 22) (fun k _ => deg_nn x 22 k) (mem_univ i);change _ ≤ N x 22 at y
    have z := degHere x i (mate x i);have ne : i≠mate x i := by intro r;rw [← r,Dself] at e;omega
    have := lengths g i (mate x i) ne;by_contra w
    rw [show D x i (mate x i)=22 by omega] at z;omega
  have := exactPair g n h;have := (farIso g e).1;have := deg_nn x 22 i;have := deg_nn x 24 i
  have y := degHere x i (mate x i);rw [h] at y
  refine ⟨?_,?_,.inr ⟨_,h⟩⟩
  · unfold residualD;split <;> omega
  unfold tired;split <;> omega

end A25.EvenCase