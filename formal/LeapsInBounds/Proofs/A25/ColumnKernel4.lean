import LeapsInBounds.Proofs.A25.BroadEnd4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


/-- Integer null vector, by pivoting; coordinates outside L are not constrained. -/
lemma columnKernel (L : Finset J) (M : I → J → ℤ) (T : Finset I) (large : L.card<T.card) :
    ∃ w : I → ℤ, (∀ i, i ∉ T → w i=0) ∧ (∃ i, w i≠0) ∧ ∀ b ∈ L, ∑ i, w i*M i b=0 := by
  induction L using Finset.induction_on generalizing M T with
  | empty =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
    refine ⟨fun j => if j=i then 1 else 0,?_,⟨i,by simp⟩,by simp⟩
    intro j hj;exact ite_eq_right (fun h : j=i => hj (h.symm ▸ hi))
  | @insert a L ha ih =>
    rw [card_insert_of_notMem ha] at large
    by_cases q : ∃ i ∈ T, M i a≠0
    · obtain ⟨i,hi,u⟩ := q
      let N (j : I) (b : J) := M i a*M j b - M j a*M i b
      obtain ⟨y,s,⟨k,hk⟩,r⟩ := ih N (T.erase i) (by rw [card_erase_of_mem hi];omega)
      have y0 : y i=0 := s i (by simp)
      have ne : k≠i := fun e => hk (e.symm ▸ y0)
      let d := ∑ j, y j*M j a
      let w (j : I) := M i a*y j - if j=i then d else 0
      refine ⟨w,?_,⟨k,?_⟩,?_⟩
      · intro j hj
        have n : j≠i := fun h => hj (h.symm ▸ hi)
        simp [w,n,s j (fun h => hj (mem_of_mem_erase h))]
      · simpa [w,ne] using mul_ne_zero u hk
      intro b hb
      have v : (∑ j, w j*M j b)=(∑ j, y j*N j b) := by
        have e (j : I) : y j*N j b=M i a*y j*M j b-y j*M j a*M i b := by unfold N;ring
        simp only [w,e,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← sum_mul,d]
      rw [v];rcases mem_insert.mp hb with rfl|h
      · simp [N,mul_comm]
      exact r b h
    push Not at q
    obtain ⟨w,s,p,v⟩ := ih M T (by omega)
    refine ⟨w,s,p,?_⟩;intro b hb;rcases mem_insert.mp hb with rfl|h
    · apply sum_eq_zero;intro i _;by_cases hi : i ∈ T
      · rw [q i hi,mul_zero]
      rw [s i hi,zero_mul]
    exact v b h

end A25.EvenCase