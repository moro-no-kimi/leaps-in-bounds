import LeapsInBounds.Proofs.A25.PinPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


noncomputable def clipFee (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  if 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u then
    max 0 (4-deg x 14 i-max 0 (deg x 14 (mate x i)-4)) else 4*tired x i
noncomputable def clipPay (x : Code 54) (a : J) (u : ℤ) (i : I) := offCost x a u i+clipFee x a u i
lemma clipPos (g : Good x) (a : J) (u : ℤ) (i : I) :
    0 ≤ clipFee x a u i ∧ sixPay x a u i ≤ clipPay x a u i ∧ 0 ≤ clipPay x a u i := by
  have := offNN x a u i;unfold clipPay sixPay clipFee;split
  · rename_i q;rw [(farTired g q.1).1];omega
  unfold residualD tired;split_ifs <;> omega
lemma clipTwin (g : Good x) (hi : i ∈ bank x a u) (hj : j ∈ bank x a u) (e : 20 ≤ D x i j) :
    8 ≤ clipPay x a u i+clipPay x a u j ∧ clipFee x a u i+clipFee x a u j = max 0 (8-deg x 14 i-deg x 14 j) := by
  have f : 20 ≤ D x j i := by rw [Dsymm];exact e
  have := (exitPos x a u i).1;have := (exitPos x a u j).1
  unfold clipPay offCost clipFee;rw [matchEq g e,matchEq g f,ite_eq_left ⟨e,hj⟩,ite_eq_left ⟨f,hi⟩];omega
lemma clipGroup (g : Good x) (s : F ⊆ bank x a u)
    (cl : ∀ i ∈ F, 20 ≤ D x i (mate x i) → mate x i ∈ bank x a u → mate x i ∈ F) :
    4*(∑ v ∈ F, tired x v) ≤ ∑ v ∈ F, clipPay x a u v := by
  let y (v : I) := if v ∈ F then clipPay x a u v - 4*tired x v else 0
  have one (v : I) (q : ¬ (20 ≤ D x v (mate x v) ∧ mate x v ∈ bank x a u)) : 0 ≤ y v := by
    unfold y clipPay clipFee;rw [ite_eq_right q];have := offNN x a u v;split <;> omega
  have pair (i : I) (_ : i ∈ univ) : 0 ≤ y i + y (mate x i) := by
    by_cases h : i ∈ F ∧ 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
    · obtain ⟨hi,e,hj⟩ := h;have r := (clipTwin g (s hi) hj e).1
      have f : 20 ≤ D x (mate x i) i := by rw [Dsymm];exact e
      unfold y;rw [ite_eq_left hi,ite_eq_left (cl i hi e hj),(farTired g e).2,(farTired g f).2];omega
    apply add_nonneg
    · by_cases hi : i ∈ F
      · exact one i (fun p => h ⟨hi,p⟩)
      simp [y,hi]
    by_cases hj : mate x i ∈ F
    · apply one;intro z;have t := cl _ hj z.1 z.2;rw [invM g] at t z
      exact h ⟨t,by rw [Dsymm];exact z.1,s hj⟩
    simp [y,hj]
  have r := sum_nonneg pair;rw [pairSum g] at r
  change 0 ≤ 2*∑ v : I, y v at r
  unfold y at r;rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,← mul_sum] at r;omega

end A25.EvenCase
