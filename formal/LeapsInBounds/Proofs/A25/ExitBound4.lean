import LeapsInBounds.Proofs.A25.Tally4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

def arrive (x : Code 54) (a : J) (u : ℤ) (j : I) :=
  ∑ i ∈ bank x a u, (if deg x 18 j=5 then (0:ℤ) else E x 18 i j)
lemma arriveBound (g : Good x) (a : J) (u : ℤ) (j : I) :
    arrive x a u j ≤ 4*deficit x j ∧ (arrive x a u j=4*deficit x j → deg x 18 j≠5 →
      deg x 18 j=4 ∧ ∀ i, D x j i=18 → i ∈ bank x a u) := by
  unfold arrive deficit
  by_cases d : deg x 18 j=5
  · simp [d]
  simp only [ite_eq_right d]
  rw [sum_congr rfl (fun i _ => Esymm x 18 i j)]
  have h := sum_add_sum_compl (bank x a u) (E x 18 j)
  change _ + _=deg x 18 j at h
  have l := sum_nonneg (s:=(bank x a u)ᶜ) fun i _ => eNonneg x 18 j i
  have r : deg x 18 j ≤ 4 := by have := cap18 g j;omega
  refine ⟨by linarith only [l,h,r],fun e _ => ⟨by linarith only [l,h,r,e],?_⟩⟩
  intro i t;by_contra n
  have y := single_le_sum (f:=E x 18 j) (fun i _ => eNonneg x 18 j i) (mem_compl.mpr n)
  rw [show E x 18 j i=1 by simp [E,t]] at y;linarith only [h,r,e,y]

lemma deficitSum4 (x : Code 54) : ∑ i, deficit x i=270-N x 18 := by
  unfold deficit N;rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin];norm_num
lemma deficitTwo (g : Good x) : 2 ≤ 270-N x 18 := by
  have l := sum_nonneg (s:=univ) fun i _ => defPos4 g i;rw [deficitSum4] at l
  have := noRegular g;have := countEven x 18 (by decide);omega
lemma bankBudget (short : ∀ i j, D x i j<20) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, ticketBill x a u i) + 2*(270-N x 18)+(∑ i ∈ (bank x a u)ᶜ, deficit x i) ≤ S x := by
  have eq : S x=3*(270-N x 18)+N x 14 := by
    unfold S;rw [sum_congr rfl (fun i _ => solo x (short i)),sum_add_distrib,← mul_sum,deficitSum4];rfl
  have z (j : I) (_ : j ∈ (bank x a u)ᶜ) : (∑ i ∈ bank x a u, E x 14 i j) ≤ deg x 14 j := by
    rw [sum_congr rfl (fun i _ => Esymm x 14 i j)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => eNonneg x 14 j i)
  have t := sum_le_sum z;rw [sum_comm] at t
  have h := sum_add_sum_compl (bank x a u) (deficit x);rw [deficitSum4] at h
  have b := sum_add_sum_compl (bank x a u) (deg x 14)
  unfold ticketBill;rw [sum_add_distrib,sum_add_distrib,eq];unfold N at *;linarith only [t,h,b]

end A25.EvenCase