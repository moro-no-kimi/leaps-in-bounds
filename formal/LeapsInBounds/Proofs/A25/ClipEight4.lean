import LeapsInBounds.Proofs.A25.ClipFee4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma clipKeep (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (_m : C.card=8) (_c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) (hj : j ∈ bank x a u)
    (e : 20 ≤ D x i j) : j ∈ F := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have jc : j ∈ C := by
    by_contra h;have t := shardWall g hu p hj h (s hi);rw [gap,ite_eq_right n.symm,Dsymm] at t;omega
  have j0 : j ∈ F := by
    by_contra h
    have l := single_le_sum (f:=fun v => rateF F v*gap x i v)
      (fun v _ => mul_nonneg (by unfold rateF;split <;> decide) (gapNN g i v)) jc
    rw [halfLine g hu p s z (.inl hi),rateF,ite_eq_right h,gap,ite_eq_right n] at l;omega
  exact j0

lemma clipHalf (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) :
    16 ≤ ∑ i ∈ C, clipPay x a u i := by
  by_cases b : ∃ i ∈ F, 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
  · obtain ⟨i,hi,e,t⟩ := b
    have y := cornersFar g hu p s m c z hi t e
    have l := (clipGroup g (s.trans p.sub) (fun v hv f h => clipKeep g hu p s m c z hv h f)).trans
      (sum_le_sum_of_subset_of_nonneg s fun v _ _ => (clipPos g a u v).2.2)
    rw [sum_congr rfl y,sum_const,nsmul_eq_mul,c] at l;exact l
  push Not at b
  have r (i : I) (hi : i ∈ F) : 4*tired x i=clipFee x a u i := by
    unfold clipFee;rw [ite_eq_right (fun q => b i hi q.1 q.2)]
  have l := payDouble x F (fun _ hi di => twoPayments g di hu p s c z hi)
  have := offDouble g hu p s
  have t := sum_le_sum_of_subset_of_nonneg (f:=clipFee x a u) s fun i _ _ => (clipPos g a u i).1
  rw [← sum_congr rfl r,← mul_sum] at t
  rw [c] at l;unfold clipPay;rw [sum_add_distrib];omega

lemma clipEight (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : lightBank x a u) (m : C.card=8) : 16 ≤ ∑ i ∈ C, clipPay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t := richBill g hu p (Subset.refl _) (fun _ hi di => uniformPayments g di hu p m y hi)
    have keep (i : I) (hi : i ∈ C) (e : 20 ≤ D x i (mate x i)) (h : mate x i ∈ bank x a u) : mate x i ∈ C := by
      by_contra q;have v := shardWall g hu p h q hi
      have n : mate x i≠i := by intro z;rw [z,Dself] at e;omega
      rw [gap,ite_eq_right n,Dsymm] at v;omega
    have r := clipGroup g p.sub keep
    have o := sum_le_sum (s:=C) fun v _ => (clipPos g a u v).2.1
    have z := sum_nonneg (s:=C) fun v _ => residualNN x v
    unfold sixPay at o;rw [sum_add_distrib] at o
    unfold shardPay at t;rw [sum_add_distrib,← mul_sum,m] at t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  exact clipHalf g hu p s m b z

lemma clipNormal (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (p : shard x a u C w) (c : C.card ≤ 8) : 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, clipPay x a u i) := by
  rcases shardGap g hu p l with d|d
  · have h := (midSix g hu p l d m).1.trans (sum_le_sum fun v _ => (clipPos g a u v).2.1);omega
  have := clipEight g hu p l (by omega);omega

end A25.EvenCase
