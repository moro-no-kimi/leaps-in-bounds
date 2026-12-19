import LeapsInBounds.Proofs.A25.MidEight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

def residualD (x : Code 54) (i : I) := if deg x 18 i=4 then (1:ℤ) else 0
lemma residualNN (x : Code 54) (i : I) : 0 ≤ residualD x i := by unfold residualD;split <;> decide
lemma residualLe (g : Good x) (i : I) : residualD x i ≤ deficit x i := by
  have := cap18 g i;unfold residualD deficit;split <;> omega
lemma midSixRow (g : Good x) (hi : i ∈ bank x a u)
    (inner : ∑ j ∈ bank x a u, gap x i j=6) :
    2*outTokens x a u i+(if deg x 18 i ≤ 3 then 1 else 0) ≤ 7+offCost x a u i+residualD x i := by
  by_cases d : deg x 18 i ≤ 3
  · have e := (exitPos x a u i).2
    have h := sum_le_sum_of_subset_of_nonneg (f:=E x 18 i) (subset_univ (bank x a u)ᶜ) (fun j _ _ => eNonneg _ _ _ _)
    change (∑ j ∈ (bank x a u)ᶜ, E x 18 i j) ≤ deg x 18 i at h
    unfold offCost outTokens;rw [sum_add_distrib];unfold exit14 at *;rw [ite_eq_left d];linarith only [d,h,e,residualNN x i]
  have z (j : I) : D x i j<20 := by
    by_contra! y
    have n : i≠j := by rintro rfl;rw [Dself] at y;omega
    have := lengths g i j n;have := (farIso g y).2.1;have := fun e => (biasedFar g (i:=i) (j:=j) e).1;omega
  have h := (oneTicket g z hi inner).2;have := cap18 g i
  unfold offCost outTokens exit14 residualD;unfold deficit at h;split <;> omega

def sixPay (x : Code 54) (a : J) (u : ℤ) (i : I) := offCost x a u i+residualD x i
lemma sixNN (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ sixPay x a u i := add_nonneg (offNN x a u i) (residualNN x i)
lemma sixLe (x : Code 54) (a : J) (u : ℤ) (i : I) : sixPay x a u i ≤ midPay x a u i := by
  unfold sixPay midPay residualD tired;split_ifs <;> omega
lemma midSix (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : lightBank x a u)
    (m : C.card=6) (b : (bank x a u).card=28) :
    10 ≤ ∑ i ∈ C, sixPay x a u i ∧
    10+(∑ i ∈ C, if deg x 18 i ≤ 3 then (1:ℤ) else 0) ≤ ∑ i ∈ C, sixPay x a u i := by
  have h := sum_le_sum (s:=C) fun i hi => midSixRow g (p.sub hi) (smallBankLine g hu p l m hi)
  have y : 26 ≤ ∑ i ∈ C, outTokens x a u i := sideToken g hu p l m b
  have t := sum_nonneg (s:=C) fun i _ => show (0:ℤ) ≤ (if deg x 18 i ≤ 3 then (1:ℤ) else 0) by split <;> decide
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,m] at h
  unfold sixPay;rw [sum_add_distrib];omega

end A25.EvenCase