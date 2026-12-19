import LeapsInBounds.Proofs.A25.Rich4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 54}

theorem moreEdges (g : Good x) : 46 ≤ ∑ i, ∑ j, choiceEdge x i j := by
  have v := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => edgeWeight x i j))
  rw [doubleSum] at v; simp only [← mul_sum] at v
  have l := (load224 g).1
  simp only [load,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  unfold N at v; unfold I at *; omega

theorem shortOnly (g : Good x) (z : ∀ i j, D x i j < 20) :
    260 ≤ N x 18 ∧ N x 14+3*(270-N x 18) ≤ 32 := by
  have s := (scoreFloor g).1
  have e : S x = N x 14+3*(270-N x 18) := by
    unfold S; rw [sum_congr rfl (fun i _ => solo x (z i)),sum_add_distrib,← mul_sum]
    simp only [deficit,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,N]; ring
  have nn : 0 ≤ N x 14 := sum_nonneg (fun i _ => deg_nn x 14 i); omega

/-- Consequences of a failure of the unrestricted target, not an exclusion. -/
theorem combined53 (bad : ¬ UpperBound 25 12 53) : ∃ y : Code 54, Good y ∧
    46 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
    0 ≤ S y ∧ S y ≤ 32 ∧ A y ≤ 132 ∧
    (1729+8*S y ≤ ∑ i, (H y i-2)*(H y i-18)) ∧
    ((∀ i j, D y i j < 20) → 260 ≤ N y 18 ∧ N y 14+3*(270-N y 18) ≤ 32) ∧
    ((174 ≤ N y 18 ∧ N y 18 ≤ 268 ∧ N y 18 % 2 = 0 ∧
       (270-N y 18 ≤ 3*S y ∨ (S y ≤ 20 ∧ 198 ≤ N y 18))) ∨
     (N y 18 = 270 ∧ ((∃ i, fan y i) ∨ sparse y))) := by
  obtain ⟨y,g,_,m⟩ := refinedCases bad
  obtain ⟨l,u,a,_,v⟩ := noNegativeTotal g
  refine ⟨y,g,moreEdges g,l,u,a,v,shortOnly g,?_⟩
  rcases m with ⟨_,e,f⟩|r
  · exact .inl ⟨(load224 g).2.1,e,f,(load224 g).2.2⟩
  exact .inr r
end A25.EvenCase
