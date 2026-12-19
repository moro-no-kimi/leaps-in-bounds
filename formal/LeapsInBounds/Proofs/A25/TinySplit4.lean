import LeapsInBounds.Proofs.A25.NoHex4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma shardHalf (p : shard x a u C w) (n : b≠a) (v : ℤ) (hv : v=1 ∨ v= -1) :
    2*(∑ j ∈ C.filter (fun j => X x j b=v), w j)=∑ j, w j := by
  let T := C.filter fun j => X x j b=v
  have y (j : I) : 2*(if X x j b=v then w j else 0)=w j+v*(w j*X x j b) := by
    rcases Xpm x j b with e|e <;> rcases hv with rfl|rfl <;> rw [e] <;> norm_num <;> ring
  have z := sum_congr (s₁:=C) rfl fun j _ => y j
  have eq : ∑ i ∈ C, w i*X x i b=0 := by
    rw [sum_subset (subset_univ C) (fun i _ hi => by rw [p.off hi,zero_mul])];exact p.z b n
  rw [← mul_sum,← sum_filter,sum_add_distrib,← mul_sum,eq,shardSum p,mul_zero,add_zero] at z
  change 2*(∑ j ∈ T, w j)=_ at z
  exact z

lemma shardEleven (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C) :
    11*w i ≤ 5*∑ j, w j := by
  have h (j : I) (_ : j ∈ univ) : w j*gap x i j ≤ 5*w j-(if i=j then 5*w i else 0) := by
    by_cases n : i=j
    · subst j;simp [gap]
    have r : gap x i j ≤5 := by
      have := lengths g i j n;have := noLast g i j;rw [gap,ite_eq_right n];omega
    rw [ite_eq_right n,sub_zero,mul_comm];exact mul_le_mul_of_nonneg_right r (p.nn _)
  have y := sum_le_sum h;rw [shardInner g hu p (p.sub hi),sum_sub_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ _)] at y;omega

lemma shardTwo (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (n : b≠a) (v : ℤ) (hv : v=1 ∨ v= -1) :
    2 ≤ (C.filter (fun j => X x j b=v)).card := by
  let T := C.filter (fun j => X x j b=v)
  have y := sum_le_sum (s:=T) fun i hi => shardEleven g hu p (mem_filter.mp hi).1
  rw [← mul_sum,sum_const,nsmul_eq_mul] at y
  have t := shardHalf p n v hv
  change 2*(∑ j ∈ T, w j)=_ at t
  change 2 ≤ T.card;by_contra! bad
  have r := mul_le_mul_of_nonneg_right (show (T.card:ℤ) ≤1 by omega) p.mass.le
  linarith only [y,r,t,p.mass]

lemma cutSize (x : Code 54) (C : Finset I) (b : J) (v : ℤ) (hv : v=1 ∨ v= -1) :
    2*((C.filter (fun j => X x j b=v)).card:ℤ)=(C.card:ℤ)+v*vec x C b := by
  have t (j : I) : 2*(if X x j b=v then (1:ℤ) else 0)=1+v*X x j b := by
    rcases hv with rfl|rfl <;> rcases Xpm x j b with y|y <;> rw [y] <;> decide
  have z := sum_congr (s₁:=C) rfl fun j _ => t j
  rw [← mul_sum,sum_boole,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_one] at z;exact z

lemma shardFour (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) :
    4 ≤ C.card ∧ (C.card=4 → ∀ b, b≠a → vec x C b=0) := by
  have q (b : J) (n : b≠a) : 4 ≤ C.card ∧ (C.card=4 → vec x C b=0) := by
    have := cutSize x C b 1 (.inl rfl);have := cutSize x C b (-1) (.inr rfl)
    have := shardTwo g hu p n 1 (.inl rfl);have := shardTwo g hu p n (-1) (.inr rfl);omega
  refine ⟨?_,fun c b n => (q b n).2 c⟩
  by_cases t : a=0
  · exact (q 1 (by rw [t];decide)).1
  exact (q 0 (Ne.symm t)).1

end A25.EvenCase
