import LeapsInBounds.Proofs.A25.Quarter4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

structure Spoke (x : Code 54) (a : J) (u : ℤ) (i : I) (F : Finset I) : Prop where
  n : i ∉ F
  m : F.card=4
  here : i ∈ bank x a u
  side : F ⊆ bank x a u
  rel : ∀ b, b≠a → 2*X x i b+vec x F b=0

lemma fiveSpoke (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=5) :
    ∃ i ∈ C, Spoke x a u i (C.erase i) := by
  obtain ⟨i,hi,y⟩ := fiveLarge g hu p m
  refine ⟨i,hi,notMem_erase _ _,by rw [card_erase_of_mem hi,m],p.sub hi,(erase_subset _ _).trans p.sub,?_⟩
  intro b n
  let T := C.filter fun j => X x j b= -X x i b
  have h : -X x i b=1 ∨ -X x i b= -1 := by have := Xpm x i b;omega
  have l (j : I) (hj : j ∈ T) : 4*w j ≤ (∑ k, w k)-1 := by
    obtain ⟨mj,v⟩ := mem_filter.mp hj
    have r : i ≠ j := by intro e;subst j;have := Xpm x i b;omega
    have := shardPair g p hi mj r;omega
  have z := sum_le_sum l;rw [← mul_sum,sum_const,nsmul_eq_mul] at z
  have r : 2*(∑ j ∈ T, w j)=∑ j, w j := shardHalf p n _ h
  have t : 3 ≤ T.card := by
    by_contra! c
    have t := mul_le_mul_of_nonneg_right (show (T.card:ℤ) ≤ 2 by omega) (show 0 ≤ (∑ j, w j)-1 by have := p.mass;omega)
    linarith only [t,z,r]
  have h1 := cutSize x C b _ h
  have h2 := cutSize x C b _ (Xpm x i b)
  have h3 := shardTwo g hu p n _ (Xpm x i b)
  have t0 : (3:ℤ) ≤ T.card := by exact_mod_cast t
  have t1 : (2:ℤ) ≤ (C.filter fun j => X x j b=X x i b).card := by exact_mod_cast h3
  have r1 := (mul_le_mul_of_nonneg_left t0 (by decide : (0:ℤ) ≤ 2)).trans_eq h1
  have r2 := (mul_le_mul_of_nonneg_left t1 (by decide : (0:ℤ) ≤ 2)).trans_eq h2
  have vv : vec x C b= -X x i b := by
    rcases Xpm x i b with e|e <;> norm_num [e,m] at r1 r2 ⊢ <;> omega
  unfold vec at vv ⊢;rw [sum_erase_eq_sub hi,vv];ring

lemma spokeLine (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F) (v : I) :
    2*gap x v i+(∑ j ∈ F, gap x v j)=(if v=i then 12 else 0)+(if v ∈ F then 6 else 0)+
      if v ∈ bank x a u then 0 else 3 := by
  have h : ∑ b, X x v b*(2*X x i b+vec x F b)=X x v a*(6*u) := by
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · unfold vec;rw [onBank.mp p.here,sum_congr rfl (fun j hj => onBank.mp (p.side hj)),sum_const,nsmul_eq_mul,p.m];push_cast;ring
    intro b _ n;rw [p.rel b n,mul_zero]
  simp only [mul_add,mul_left_comm (X x v _) (2:ℤ),sum_add_distrib,← mul_sum,rowVec] at h
  change 2*dot x v i + _ = _ at h
  simp only [gapLine g,diagU,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_ite_eq,p.m] at h
  simp only [onBank];rcases Xpm x v a with l|l <;> rcases hu with rfl|rfl <;> rw [l] at h ⊢ <;> norm_num at h ⊢ <;> split_ifs at h ⊢ <;> linarith! only [h]

end A25.EvenCase