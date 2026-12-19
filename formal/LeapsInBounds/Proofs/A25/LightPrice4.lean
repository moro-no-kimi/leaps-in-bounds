import LeapsInBounds.Proofs.A25.ExitBound4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma lapseFlip (x : Code 54) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, lapse x a u i) = ∑ j ∈ (bank x a u)ᶜ, arrive x a u j := by
  unfold lapse arrive;rw [sum_comm]

/-- All four missing incidences must lie on the opposite side; every tip
    of a deficient root must hit the chosen bank. -/
theorem lightPrice (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (l : lightBank x a u) (m : 28 ≤ (bank x a u).card) :
    S x=32 ∧ 270-N x 18=4 ∧ ∀ i, deg x 18 i≠5 → i ∉ bank x a u ∧
      deg x 18 i=4 ∧ ∀ j, D x i j=18 → j ∈ bank x a u := by
  have b := bankBudget short a u
  have v := sum_nonneg (s:=(bank x a u)ᶜ) fun i _ => defPos4 g i
  have y := sum_nonneg (s:=bank x a u) fun i _ => defPos4 g i
  have h := sum_add_sum_compl (bank x a u) (deficit x);rw [deficitSum4] at h
  have d := deficitTwo g;have t := (scoreFloor g).1
  obtain ⟨r,c⟩ := fullBill g short hu l (le_antisymm (bank28 g hu l) m) (by omega)
  unfold tally at c;rw [sum_add_distrib,sum_add_distrib,lapseFlip] at c
  have nn (j : I) (_ : j ∈ (bank x a u)ᶜ) : 0 ≤ 4*deficit x j-arrive x a u j :=
    sub_nonneg.mpr (arriveBound g a u j).1
  have z := sum_nonneg nn;rw [sum_sub_distrib,← mul_sum] at z
  change (∑ i ∈ bank x a u, deficit x i)+(∑ i ∈ (bank x a u)ᶜ, deficit x i)=270-N x 18 at h
  have f : (∑ i ∈ bank x a u, deficit x i)=0 := by omega
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  have n : i ∉ bank x a u := by
    intro h;have q := single_le_sum (f:=deficit x) (fun i _ => defPos4 g i) h
    rw [f] at q;unfold deficit at q;have := cap18 g i;omega
  have q := single_le_sum nn (mem_compl.mpr n);rw [sum_sub_distrib,← mul_sum] at q
  have := (arriveBound g a u i).1
  exact ⟨n,(arriveBound g a u i).2 (by omega) hi⟩

end A25.EvenCase