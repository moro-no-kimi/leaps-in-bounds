import LeapsInBounds.Proofs.A25.FlatColumns4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
/-- The far-pair levy is collected only where the endpoints agree. -/
def duplex (x : Code 54) (i j : I) : ℤ :=
  max (if deg x 18 i+deg x 18 j≤3 then 8 else 0) (deg x 18 i+deg x 18 j+deg x 14 i+deg x 14 j-6)
def singleRent (x : Code 54) (i : I) (a : J) := 2*deg x 14 i+4*deficit x i+4*deficit x i*shade x i a
noncomputable def levy (x : Code 54) (i : I) (a : J) :=
  if mate x i=i then singleRent x i a else if a ∈ same x i (mate x i) then duplex x i (mate x i) else 0
lemma levySolo (z : ∀ v, D x i v<20) (a : J) : levy x i a=singleRent x i a := by
  rcases matchCases x i with ⟨r,_⟩|e
  · rw [levy,ite_eq_left r]
  exact (not_lt.mpr e (z _)).elim
lemma levyFar (g : Good x) (e : 20 ≤ D x i j) (a : J) :
    levy x i a=if a ∈ same x i j then duplex x i j else 0 := by
  have n : j≠i := by rintro rfl;rw [Dself] at e;omega
  rw [levy,matchEq g e,ite_eq_right n]
lemma levyPos (g : Good x) (i : I) (a : J) : 0 ≤ levy x i a := by
  have r := defPos4 g i;have b := deg_nn x 14 i
  have t := mul_nonneg (show 0 ≤ 4*deficit x i by omega) (shadeNN x i a)
  unfold levy singleRent duplex;split_ifs <;> omega
lemma levyMin (g : Good x) (z : ∀ v, D x i v<20) (a : J) :
    2*deg x 14 i+4*deficit x i ≤ levy x i a := by
  have r := defPos4 g i
  rw [levySolo z,singleRent];exact le_add_of_nonneg_right (mul_nonneg (by omega) (shadeNN x i a))
lemma levyClosed (g : Good x) (e : 20 ≤ D x i j) (hi : i ∈ bank x a u) (hj : j ∈ bank x a u) :
    levy x i a=duplex x i j ∧ levy x j a=duplex x i j := by
  have h : x i a=x j a := by
    have r := (onBank.mp hi).trans (onBank.mp hj).symm
    unfold X at r;cases h : x i a <;> cases w : x j a <;> rw [h,w] at r <;> contradiction
  rw [levyFar g e,levyFar g (show 20 ≤ D x j i by rw [Dsymm];exact e)]
  simp [same,h];unfold duplex;rw [add_comm (deg x 18 j),add_right_comm _ (deg x 14 j)]

lemma levySize (g : Good x) (e : 20 ≤ D x i j) :
    0 ≤ duplex x i j ∧ (25-D x i j)*duplex x i j ≤ 5*(waste x i+waste x j) := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have h := isoInfo g e;have t := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e);rw [Dsymm x j i] at t
  have := lengths g i j n;have := noLast g i j;have := deg_nn x 14 i;have := deg_nn x 14 j
  unfold duplex waste deficit
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · have y := (h.1 m).1;have z := (t.1 m).1;have := fiveTips20 g m;have := (farCharges g e).2.1 m
    rw [m];split <;> omega
  have := h.2.1 m;have := t.2.1 m;have := fiveMarks g m;rw [m];split <;> omega

end A25.EvenCase