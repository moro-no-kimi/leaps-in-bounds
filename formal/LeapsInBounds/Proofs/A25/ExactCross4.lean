import LeapsInBounds.Proofs.A25.ExactPair4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma exactLight (g : Good x) (n : N x 18=260) (a : J) (u : ℤ) : lightBank x a u := by
  by_contra h;unfold lightBank at h;push Not at h
  obtain ⟨i,hi,z⟩ := h
  have := blindCap g (blindTip hi z)
  rcases (exactRow g n i).2.2 with d|⟨j,e⟩
  · omega
  have := (blockedPair g e.ge hi z).1;have := exactPair g n e;omega
lemma exactBudget (g : Good x) (n : N x 18=260) :
    (∑ v, residualD x v)=0 ∧ (∑ v, tired x v)=4 ∧ 5 < parityCount x ∧ N x 14 ≤ 34 := by
  have r : (∑ v, residualD x v)=0 := sum_eq_zero fun v _ => (exactRow g n v).1
  have t : (∑ v, tired x v)=4 := (sum_congr rfl fun v _ => (exactRow g n v).2.1).trans (at260 g n).1
  obtain ⟨a,p⟩ := anyActive g
  obtain ⟨u,hu,m,_⟩ := midActive g a p
  have := hardPrice g hu (exactLight g n a u) m
  have := (at260 g n).2.2;have b := budget32 g;have := (activeRange g).1
  have := sq_nonneg (parityCount x-11)
  refine ⟨r,t,?_,by omega⟩
  by_contra h;rw [show parityCount x=5 by omega] at b;norm_num at b;omega
lemma exactCross (g : Good x) (n : N x 18=260) (e : D x i j=20) (v : ev x a=1) (d : x i a≠x j a) :
    H x i+H x j=20 ∧ ∀ k ∈ ({i,j} : Finset I)ᶜ, deg x 18 k≤3 → 3 ≤ deg x 14 k → pref x k a≠1 := by
  let T := ({i,j} : Finset I)ᶜ
  obtain ⟨u,hu,m,p⟩ := midActive g a v
  let B := bank x a u
  have y : X x i a≠X x j a := by
    unfold X;cases h : x i a <;> cases q : x j a <;> simp [h,q] at d ⊢ <;> decide
  have := Xpm x i a;have := Xpm x j a
  have c := savedCross g e.ge hu m (exactLight g n a u) (by rw [onBank,onBank];omega) (by rw [onBank,onBank];omega)
  obtain ⟨r,t,_,b⟩ := exactBudget g n
  have lo : 24 ≤ ∑ k ∈ B ∩ T, savedCut x T B k := c.resolve_right (by omega)
  have hi := cutBill x T B
  have le := sum_le_sum (s:=B ∩ T) fun k _ => savedBound x T B k
  have z : (∑ z ∈ T, ∑ v ∈ T, E x 14 z v)+2*(deg x 14 i+deg x 14 j)=N x 14 := farErase e.ge
  have := exactPair g n e;have := flatSum g i j
  refine ⟨by omega,?_⟩
  intro k hk f h a0
  have w : 0 < cutPrice x T B k := by
    have s : (∑ v ∈ T, E x 14 k v)+(∑ v ∈ ({i,j} : Finset I), E x 14 k v)=deg x 14 k :=
      (add_comm _ _).trans (sum_add_sum_compl _ _)
    have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
    rw [sum_pair ne] at s
    have cap (l : I) : E x 14 k l ≤ 1 := by unfold E;split <;> decide
    have := cap i;have := cap j;have := residualNN x k
    have := sum_nonneg (s:=Bᶜ ∩ T) fun l _ => eNonneg x 14 k l
    unfold cutPrice;omega
  have lt := sum_lt_sum (s:=B ∩ T) (fun l _ => savedBound x T B l)
    ⟨k,mem_inter.mpr ⟨(p _).mpr a0,hk⟩,savedStrict x T B k f w⟩
  omega

end A25.EvenCase
