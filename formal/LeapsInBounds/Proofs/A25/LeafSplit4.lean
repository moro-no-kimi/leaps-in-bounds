import LeapsInBounds.Proofs.A25.LeafCap4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma leafFive (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) : 5 ≤ C.card := by
  have e := sum_le_sum (fun i hi => leafBound g short hu p l (i:=i) hi)
  rw [← mul_sum,shardSum p,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at e
  have t := (leavesMono x (subset_univ C)).trans (leafCount g short).2.2
  have n := p.mass;unfold leaves at t
  by_contra! b
  have r := mul_le_mul_of_nonneg_right (show (C.card:ℤ)≤4 by omega) n.le
  have s := mul_le_mul_of_nonneg_left t (show 0 ≤ (∑ j, w j)-1 by omega)
  linarith only [r,s,e]
lemma leafSplit (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) (h : leaves x C ≤ 1) (n : b ≠ a) (v : ℤ) (hv : v=1 ∨ v= -1) :
    3 ≤ (C.filter fun j => X x j b=v).card := by
  let T := C.filter fun j => X x j b=v
  have sub : T ⊆ C := filter_subset _ _
  have y (j : I) : 2*(if X x j b=v then w j else 0)=w j+v*(w j*X x j b) := by
    rcases Xpm x j b with e|e <;> rcases hv with rfl|rfl <;> rw [e] <;> norm_num <;> ring
  have z := sum_congr (s₁:=C) rfl fun j _ => y j
  have eq : ∑ i ∈ C, w i*X x i b=0 := by
    rw [sum_subset (subset_univ C) (fun i _ hi => by rw [p.off hi,zero_mul])];exact p.z b n
  rw [← mul_sum,← sum_filter,sum_add_distrib,← mul_sum,eq,shardSum p,mul_zero,add_zero] at z
  change 2*(∑ j ∈ T, w j)=_ at z
  have e := sum_le_sum (s:=T) (fun i hi => leafBound g short hu p l (sub hi))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at e
  have t := (leavesMono x sub).trans h
  have k := p.mass;unfold leaves at t
  change 3 ≤ T.card;by_contra! bad
  have r := mul_le_mul_of_nonneg_right (show (T.card:ℤ)≤2 by omega) k.le
  have s := mul_le_mul_of_nonneg_left t (show 0 ≤ (∑ j, w j)-1 by omega)
  linarith only [r,s,e,z]
lemma leafBalanced (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) (h : leaves x C ≤ 1) :
    6 ≤ C.card ∧ (C.card=6 → ∀ b, b ≠ a → vec x C b=0) := by
  have q (b : J) (n : b ≠ a) : 6 ≤ C.card ∧ (C.card=6 → vec x C b=0) := by
    have e (v : ℤ) (hv : v=1 ∨ v= -1) : 6 ≤ (C.card:ℤ)+v*vec x C b := by
      have t (j : I) : 2*(if X x j b=v then (1:ℤ) else 0)=1+v*X x j b := by
        rcases hv with rfl|rfl <;> rcases Xpm x j b with u|u <;> rw [u] <;> decide
      have z := sum_congr (s₁:=C) rfl fun j _ => t j
      rw [← mul_sum,← sum_filter,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at z
      have y : (3:ℤ) ≤ (C.filter fun j => X x j b=v).card := by exact_mod_cast leafSplit g short hu p l h n v hv
      unfold vec;linarith only [z,y]
    have := e 1 (.inl rfl);have := e (-1) (.inr rfl);omega
  have m : 6 ≤ C.card := by
    by_cases t : a=0
    · exact (q 1 (by rw [t];decide)).1
    exact (q 0 (Ne.symm t)).1
  exact ⟨m,fun y b n => (q b n).2 y⟩

end A25.EvenCase