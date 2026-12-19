import LeapsInBounds.Proofs.A25.HexLine4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


/-- Charge only outside a mate-closed set, retaining its actual cost. -/
lemma closedCut (g : Good x) (T : Finset I) (keep : ∀ i ∈ T, mate x i ∈ T)
    (f : I → ℤ) (nn : ∀ i, 0 ≤ f i) (hit : ∀ i ∉ T, leanRoot x i → 1 ≤ f i)
    (w : ℤ) (dw : w=2 ∨ (w=1 ∧ 15 ≤ S x)) :
    ((Tᶜ).card:ℤ) ≤ (∑ i ∈ Tᶜ, f i)+w*(S x-∑ i ∈ T, score x i) := by
  let p (i : I) := if i ∈ Tᶜ then f i+w*score x i-1 else 0
  have y (i : I) (_ : i ∈ univ) : 0 ≤ p i+p (mate x i) := by
    by_cases b : i ∈ T
    · simp [p,b,keep i b]
    have a : mate x i ∉ T := by intro l;exact b (invM g i ▸ keep _ l)
    simp only [p,ite_eq_left (mem_compl.mpr a),ite_eq_left (mem_compl.mpr b)]
    have := nn i;have := nn (mate x i)
    rcases matchCases x i with ⟨r,z⟩|e
    · have := defPos4 g i;have := deg_nn x 14 i;have m : deg x 18 i=5 → deg x 14 i=0 → 1 ≤ f i := fun a c => hit i b ⟨a,c,z⟩
      rw [r,solo x z];unfold deficit at *
      rcases dw with h|⟨h,_⟩ <;> rw [h] <;> omega
    have := positiveFar g e;have := unitLimits g e
    rcases dw with h|⟨h,_⟩ <;> rw [h] <;> omega
  have v := sum_nonneg y;rw [pairSum g] at v
  simp only [p,← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at v
  have r : S x-(∑ i ∈ T, score x i)=∑ i ∈ Tᶜ, score x i := by unfold S;rw [← sum_add_sum_compl T,add_sub_cancel_left]
  rw [r];linarith only [v]

lemma cutDegree (x : Code 54) (T : Finset I) (d : ℤ) :
    (∑ i ∈ Tᶜ, ∑ j ∈ T, E x d i j) + (∑ i ∈ T, ∑ j ∈ T, E x d i j) = ∑ j ∈ T, deg x d j := by
  rw [add_comm,sum_add_sum_compl,sum_comm];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _;exact Esymm x d i j

end A25.EvenCase