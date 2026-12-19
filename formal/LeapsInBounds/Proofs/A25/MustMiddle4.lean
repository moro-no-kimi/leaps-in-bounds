import LeapsInBounds.Proofs.A25.LastToll4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


theorem middleEdge (g : Good x) : ∃ i j, D x i j=20 ∨ D x i j=22 := by
  obtain ⟨i,j,e⟩ := mustFar g
  have n : i ≠ j := by rintro rfl;rw [Dself] at e;omega
  have := lengths g i j n;have := noLast g i j;exact ⟨i,j,by omega⟩

lemma middlePrice (g : Good x) (i : I) : 2*deg x 20 i+5*deg x 22 i ≤ deficit x i := by
  rcases matchCases x i with ⟨_,z⟩|e
  · have zero (r : ℤ) (p : 20 ≤ r) : deg x r i=0 := by
      apply sum_eq_zero;intro j _;unfold E;have := z j;split <;> omega
    rw [zero 20 (by decide),zero 22 (by decide)];have := defPos4 g i;omega
  have r := farIso g e;have := deg_nn x 20 i;have := deg_nn x 22 i;have := deg_nn x 24 i
  unfold deficit
  by_cases t : D x i (mate x i)=20
  · have := (biasedFar g t).1;have u := degHere x i (mate x i);rw [t] at u;omega
  have n : i ≠ mate x i := by intro a;rw [← a,Dself] at e;omega
  have := lengths g i _ n;have := r.2.1 (by omega);omega

theorem middleTotals (g : Good x) : N x 24=0 ∧ 2 ≤ N x 20+N x 22 ∧
    2*N x 20+5*N x 22 ≤ 270-N x 18 ∧ N x 18 ≤ 266 := by
  have z : N x 24=0 := by
    apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;exact ite_eq_right (noLast g i j)
  have h := sum_le_sum (s:=univ) fun i _ => middlePrice g i
  rw [sum_add_distrib,← mul_sum,← mul_sum,deficitSum4] at h
  change 2*N x 20+5*N x 22 ≤ _ at h
  obtain ⟨i,j,e⟩ := middleEdge g
  have u : 1 ≤ N x (D x i j) := (degHere x i j).trans (single_le_sum (fun a _ => deg_nn x (D x i j) a) (mem_univ i))
  have pos (r : ℤ) : 0 ≤ N x r := sum_nonneg (fun i _ => deg_nn x r i)
  have := countEven x 20 (by decide);have := countEven x 22 (by decide);have := pos 20;have := pos 22
  rcases e with p|p <;> rw [p] at u <;> omega

end A25.EvenCase
