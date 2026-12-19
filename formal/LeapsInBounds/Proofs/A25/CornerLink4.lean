import LeapsInBounds.Proofs.A25.CashLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma cornerLink (p : shard x a u C w) (s : F ⊆ C) 
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (b : J) :
    b≠a → 2*vec x C b=vec x F b := by
  intro n
  let W := ∑ j, w j
  have e (v : I) (hv : v ∈ C) :
      12*(w v*X x v b)= W*(2*X x v b-(if v ∈ F then X x v b else 0)) := by
    rw [← mul_assoc,z v hv];unfold rateF W;split <;> ring
  have y := sum_congr rfl e
  rw [← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr s,
      sum_subset (subset_univ C) (fun i _ hi => by rw [p.off hi,zero_mul]),show (∑ i, w i*X x i b)=0 from p.z b n,mul_zero] at y
  have k := (mul_eq_zero.mp y.symm).resolve_left (ne_of_gt p.mass)
  exact sub_eq_zero.mp k
lemma cornerLess (g : Good x) (p : shard x a u C w) (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F)
    (y : ∃ v, v≠a ∧ vec x C v≠0) : (∑ j ∈ F, gap x i j)<6 := by
  have h (b : J) : -2 ≤ X x i b*vec x F b := by
    have t (k : I) (_ : k ∈ F.erase i) : -1 ≤ X x i b*X x k b := by
      rcases Xpm x i b with u|u <;> rcases Xpm x k b with v|v <;> rw [u,v] <;> decide
    have r := sum_le_sum t
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,c,← mul_sum] at r
    rw [vec,← add_sum_erase _ _ hi,mul_add];norm_num at r
    rcases Xpm x i b with e|e <;> rw [e] at r ⊢ <;> omega
  have l (b : J) (n : b≠a) : 0 ≤ X x i b*vec x F b ∧ (vec x C b≠0 → 4 ≤ X x i b*vec x F b) := by
    have := cornerFour p s m z b n;have := cornerLink p s z b n;have v := h b
    rcases Xpm x i b with e|e <;> rw [e] at v ⊢ <;> omega
  obtain ⟨b,n,r⟩ := y
  have t := ((l b n).2 r).trans (single_le_sum (f:=fun v => X x i v*vec x F v)
    (s:=univ.erase a) (fun v hv => (l v (ne_of_mem_erase hv)).1) (mem_erase.mpr ⟨n,mem_univ b⟩))
  have u0 : X x i a*vec x F a=4 := by
    rw [vec,mul_sum];have v (j : I) (hj : j ∈ F) : X x i a*X x j a=1 := by
      have w : X x j a=X x i a := (onBank.mp (p.sub (s hj))).trans (onBank.mp (p.sub (s hi))).symm
      rw [w];rcases Xpm x i a with e|e <;> rw [e] <;> decide
    rw [sum_congr rfl v,sum_const,nsmul_eq_mul,c];decide
  have v := rowVec x i F
  rw [← add_sum_erase _ _ (mem_univ a),u0] at v
  simp only [gapLine g,diagU,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,c,sum_ite_eq,hi,ite_true] at v
  norm_num at v t;linarith! only [v,t]

end A25.EvenCase