import LeapsInBounds.Proofs.A25.RentSum4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma boundThird (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=6) (hi : i ∈ C) :
    3*w i < ∑ j, w j := by
  by_contra! bad
  by_cases e : ∃ j ∈ C, 20 ≤ D x i j
  · obtain ⟨j,hj,t⟩ := e
    have n : i≠j := by rintro rfl;rw [Dself] at t;omega
    have y := single_le_sum (f:=fun k => w k*gap x j k) (fun k _ => mul_nonneg (p.nn _) (gapNN g j k)) (mem_univ i)
    rw [shardInner g hu p (p.sub hj),gapRev,gap,ite_eq_right n] at y
    have := shardPair g p hi hj n;have := p.pos hi
    have := mul_le_mul_of_nonneg_left (show (4:ℤ) ≤ (D x i j-12)/2 by omega) (p.nn i);omega
  push Not at e
  have all (j : I) (hj : j ∈ C.erase i) : D x i j=18 := by
    have f (k : I) (hk : k ∈ C.erase i) : 0 ≤ 3*w k-w k*gap x i k := by
      obtain ⟨n,h⟩ := mem_erase.mp hk
      have := e k h;rw [gap,ite_eq_right n.symm,mul_comm (3:ℤ)]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by omega) (p.nn _))
    have y := single_le_sum f hj
    rw [sum_sub_distrib,← mul_sum] at y
    have t := shardInnerC g hu p (p.sub hi);rw [← add_sum_erase _ _ hi,show gap x i i=0 by simp [gap],mul_zero,zero_add] at t
    have z := shardSum p;rw [← add_sum_erase _ _ hi] at z
    obtain ⟨n,h⟩ := mem_erase.mp hj
    have r : 3*w j=w j*gap x i j := by have := f j hj;omega
    rw [mul_comm] at r
    have d := mul_left_cancel₀ (ne_of_gt (p.pos h)) r;rw [gap,ite_eq_right n.symm] at d
    have := e j h;have := lengths g i j n.symm;omega
  have sub : C.erase i ⊆ shell x i 18 := fun j h => mem_filter.mpr ⟨mem_univ _,all j h⟩
  have r := card_le_card sub;rw [card_erase_of_mem hi,m] at r
  have y : ∀ j ∉ bank x a u, D x i j < 18 := by
    intro j hj;by_contra! h
    have n : i≠j := by rintro rfl;exact hj (p.sub hi)
    have t := single_le_sum (f:=fun k => w k*gap x j k) (fun k _ => mul_nonneg (p.nn _) (gapNN g j k)) (mem_univ i)
    have := shardOuter g hu p hj;rw [gapRev,gap,ite_eq_right n] at t
    have := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ (D x i j-12)/2 by omega) (p.nn i);have := p.pos hi;omega
  have := blindCap g (blindTip (p.sub hi) y);have := shell_card x i 18;omega

lemma doubleHeavy (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=6) :
    (∃ f, shard x a u C f ∧ ∀ i ∈ C, 6*f i ≤ ∑ j, f j) ∨
    ∃ i ∈ C, ∃ j ∈ C, i≠j ∧ (∑ k, w k)<6*w i ∧ (∑ k, w k)<6*w j := by
  by_cases h : ∀ b, b≠a → vec x C b=0
  · left;let f (i : I) : ℤ := if i ∈ C then 1 else 0
    refine ⟨f,⟨p.sub,p.ne,by ext;simp [onCarrier,f],fun i => by unfold f;split <;> decide,?_⟩,?_⟩
    · intro b n;simpa [linX,f,ite_mul,← sum_filter,vec] using h b n
    intro i hi;simp [f,hi,m]
  push Not at h;obtain ⟨b,n,y⟩ := h
  have e : ∃ v : ℤ, (v=1 ∨ v= -1) ∧ (C.filter (fun i => X x i b=v)).card=2 := by
    have := cutSize x C b 1 (.inl rfl);have := cutSize x C b (-1) (.inr rfl)
    have := shardTwo g hu p n 1 (.inl rfl);have := shardTwo g hu p n (-1) (.inr rfl)
    rcases lt_or_gt_of_ne y with z|z
    · exact ⟨1,.inl rfl,by omega⟩
    exact ⟨-1,.inr rfl,by omega⟩
  obtain ⟨v,hv,q⟩ := e;obtain ⟨i,j,t,eq⟩ := card_eq_two.mp q
  have sub := filter_subset (fun i => X x i b=v) C;rw [eq,insert_subset_iff,singleton_subset_iff] at sub
  have r := shardHalf p n v hv;rw [eq,sum_pair t] at r
  have := boundThird g hu p m sub.1;have := boundThird g hu p m sub.2
  exact .inr ⟨i,sub.1,j,sub.2,t,by omega,by omega⟩

end A25.EvenCase