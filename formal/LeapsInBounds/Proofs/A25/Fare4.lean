import LeapsInBounds.Proofs.A25.DoubleHeavy4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
/-- The far-pair tariff is collected only where the endpoints agree. -/
def fare (x : Code 54) (i j : I) : ℤ :=
  max (if deg x 18 i=0 then 8 else 0) (deg x 18 i+deg x 18 j+deg x 14 i+deg x 14 j-6)
def soloFare (x : Code 54) (i : I) (a : J) := 2*deg x 14 i+2*deficit x i+6*shade x i a
noncomputable def tariff (x : Code 54) (i : I) (a : J) :=
  if mate x i=i then soloFare x i a else if a ∈ same x i (mate x i) then fare x i (mate x i) else 0
lemma tariffSolo (z : ∀ v, D x i v<20) (a : J) : tariff x i a=soloFare x i a := by
  rcases matchCases x i with ⟨r,_⟩|e
  · rw [tariff,ite_eq_left r]
  exact (not_lt.mpr e (z _)).elim
lemma tariffFar (g : Good x) (e : 20 ≤ D x i j) (a : J) :
    tariff x i a=if a ∈ same x i j then fare x i j else 0 := by
  have n : j≠i := by rintro rfl;rw [Dself] at e;omega
  rw [tariff,matchEq g e,ite_eq_right n]
lemma tariffPos (g : Good x) (i : I) (a : J) : 0 ≤ tariff x i a := by
  have r := defPos4 g i;have b := deg_nn x 14 i
  have t := mul_nonneg (show (0:ℤ) ≤ 6 by decide) (shadeNN x i a)
  unfold tariff soloFare fare;split_ifs <;> omega
lemma tariffMin (_g : Good x) (z : ∀ v, D x i v<20) (a : J) :
    2*deg x 14 i+2*deficit x i ≤ tariff x i a := by
  rw [tariffSolo z,soloFare];exact le_add_of_nonneg_right (mul_nonneg (by decide) (shadeNN x i a))
lemma tariffClosed (g : Good x) (e : 20 ≤ D x i j) (hi : i ∈ bank x a u) (hj : j ∈ bank x a u) :
    tariff x i a=fare x i j ∧ tariff x j a=fare x j i := by
  have h : x i a=x j a := by
    have r := (onBank.mp hi).trans (onBank.mp hj).symm
    unfold X at r;cases h : x i a <;> cases w : x j a <;> rw [h,w] at r <;> contradiction
  rw [tariffFar g e,tariffFar g (show 20 ≤ D x j i by rw [Dsymm];exact e)]
  simp [same,h]

lemma tariffBlock (g : Good x) (_hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C)
    (t : ∀ j ∉ bank x a u, D x i j < 18) : 8 ≤ tariff x i a := by
  rcases matchCases x i with ⟨_,z⟩|e
  · have v := blindTip (p.sub hi) t;have := blindCap g v;have := deg_nn x 14 i
    rw [tariffSolo z,soloFare,shade,v];unfold deficit;split <;> omega
  generalize eq : mate x i=j at e
  have hj : j ∈ bank x a u := by by_contra n;have := t j n;omega
  have d : deg x 18 i=0 := by
    apply sum_eq_zero;intro k _;unfold E;split
    · rename_i h
      have hk : k ∈ bank x a u := by by_contra n;have := t k n;omega
      have n : j≠k := by rintro rfl;omega
      have := rim (p.sub hi) hj hk;have := g _ _ n;omega
    rfl
  rw [(tariffClosed g e (p.sub hi) hj).1,fare,ite_eq_left d];exact le_max_left _ _

end A25.EvenCase