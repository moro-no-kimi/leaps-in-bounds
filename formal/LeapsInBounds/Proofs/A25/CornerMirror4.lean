import LeapsInBounds.Proofs.A25.ShieldTriple4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

/-- The four half-weight corners have zero binary sum. -/
lemma cornerFour (p : shard x a u C w) (s : F ⊆ C) (m : C.card=8)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (b : J) :
    b≠a → vec x F b % 4=0 := by
  intro n
  let W := ∑ j, w j
  have e (v : I) (hv : v ∈ C) :
      12*(w v*X x v b)= W*(2*X x v b-(if v ∈ F then X x v b else 0)) := by
    rw [← mul_assoc,z v hv];unfold rateF W;split <;> ring
  have y := sum_congr rfl e
  rw [← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr s,
      sum_subset (subset_univ C) (fun i _ hi => by rw [p.off hi,zero_mul]),show (∑ i, w i*X x i b)=0 from p.z b n,mul_zero] at y
  have k := (mul_eq_zero.mp y.symm).resolve_left (ne_of_gt p.mass)
  change 2*vec x C b-vec x F b=0 at k;have t := vecParity x C b;rw [m] at t;omega

lemma cornersOpposite (p : shard x a u C w) (s : F ⊆ C) (m : C.card=8)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j))
    (hi : i ∈ F) (hj : j ∈ F) (n : i≠j) (v : (F.erase i).erase j={k,l}) (kl : k≠l) :
    D x k l=D x i j := by
  have q (b : J) (_ : b ∈ univ) : bit (x k b ^^ x l b)=bit (x i b ^^ x j b) := by
    by_cases t : b=a
    · subst b
      have hk : k ∈ F := mem_of_mem_erase (mem_of_mem_erase (v.symm ▸ (show k ∈ ({k,l}:Finset I) by simp)))
      have hl : l ∈ F := mem_of_mem_erase (mem_of_mem_erase (v.symm ▸ (show l ∈ ({k,l}:Finset I) by simp)))
      rw [sameSide (p.sub (s hk)) (p.sub (s hl)),sameSide (p.sub (s hi)) (p.sub (s hj))];simp
    have y := cornerFour p s m z b t
    have j0 : j ∈ F.erase i := mem_erase.mpr ⟨n.symm,hj⟩
    rw [vec,← add_sum_erase _ _ hi,← add_sum_erase _ _ j0,v,sum_pair kl] at y
    unfold X at y;revert y;cases x i b <;> cases x j b <;> cases x k b <;> cases x l b <;> decide
  exact sum_congr rfl q

lemma cornersFar (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (hj : j ∈ bank x a u)
    (e : 20 ≤ D x i j) : ∀ k ∈ F, tired x k=1 := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have jc : j ∈ C := by
    by_contra h;have t := shardWall g hu p hj h (s hi);rw [gap,ite_eq_right n.symm,Dsymm] at t;omega
  have j0 : j ∈ F := by
    by_contra h
    have l := single_le_sum (f:=fun v => rateF F v*gap x i v)
      (fun v _ => mul_nonneg (by unfold rateF;split <;> decide) (gapNN g i v)) jc
    rw [halfLine g hu p s z (.inl hi),rateF,ite_eq_right h,gap,ite_eq_right n] at l;omega
  have y : j ∈ F.erase i := mem_erase.mpr ⟨n.symm,j0⟩
  obtain ⟨k,l,kl,v⟩ := card_eq_two.mp (show ((F.erase i).erase j).card=2 by rw [card_erase_of_mem y,card_erase_of_mem hi,c])
  have t := cornersOpposite p s m z hi j0 n v kl
  intro b hb
  by_cases bi : b=i
  · subst b;exact (farTired g e).2
  by_cases bj : b=j
  · subst b;exact (farTired g (i:=j) (j:=i) (by rw [Dsymm];exact e)).2
  have w : b ∈ (F.erase i).erase j := mem_erase.mpr ⟨bj,mem_erase.mpr ⟨bi,hb⟩⟩
  rw [v,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl
  · exact (farTired g (i:=b) (j:=l) (by omega)).2
  exact (farTired g (i:=b) (j:=k) (by rw [Dsymm];omega)).2

end A25.EvenCase