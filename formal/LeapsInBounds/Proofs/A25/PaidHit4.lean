import LeapsInBounds.Proofs.A25.EightSplit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

/-- A row outside C with unique 18-hit in F, and a 14-hit somewhere in C. -/
def paysHit (x : Code 54) (C F : Finset I) (i j : I) := D x j i=18 ∧
    (∀ k ∈ F, D x j k=18 → k=i) ∧ ∃ v ∈ C, D x j v=14
lemma manyPaid (x : Code 54) (C F : Finset I) (h : ∀ i ∈ F, ∃ j, paysHit x C F i j) :
    (F.card:ℤ) ≤ ∑ v ∈ C, deg x 14 v := by
  classical
  choose! y t using h
  have inj : Set.InjOn y F := by
    intro i hi j hj e
    have p := (t i hi).1;rw [e] at p;exact (t j hj).2.1 i hi p
  have r (j : I) (hj : j ∈ F.image y) : 1 ≤ ∑ v ∈ C, E x 14 j v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨v,hv,e⟩ := (t i hi).2.2
    have b := single_le_sum (f:=E x 14 (y i)) (fun k _ => eNonneg x 14 (y i) k) hv
    rwa [show E x 14 (y i) v=1 by simp [E,e]] at b
  have b := sum_le_sum r;rw [sum_const,nsmul_eq_mul,mul_one,card_image_of_injOn inj,sum_comm] at b
  apply b.trans;apply sum_le_sum;intro v _
  rw [sum_congr rfl (fun j _ => Esymm x 14 j v)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => eNonneg x 14 v j

lemma gapAt18 (e : D x i j=18) : gap x i j=3 := by
  have n : i ≠ j := by rintro rfl;rw [Dself] at e;omega
  simp [gap,n,e]
lemma outer18 (g : Good x) (hi : i ∈ bank x a u) (d : deg x 18 i=5) :
    ∃ j ∉ bank x a u, D x i j=18 := by
  by_contra! n;have z : (∑ j ∈ (bank x a u)ᶜ, E x 18 i j)=0 := by
    apply sum_eq_zero;intro j hj;exact ite_eq_right (n j (mem_compl.mp hj))
  have := outerTips g hi d;omega
lemma eightUniform (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=8)
    (y : ∀ c, c≠a → vec x C c=0) (hj : j ∉ bank x a u) : ∑ i ∈ C, gap x j i=4 := by
  have e := rowVec x j C
  have t : X x j a= -u := by have := Xpm x j a;rw [onBank] at hj;omega
  have v : vec x C a=8*u := by
    unfold vec;rw [sum_congr rfl (fun i hi => onBank.mp (p.sub hi)),sum_const,nsmul_eq_mul,m];norm_num
  have n : j ∉ C := fun h => hj (p.sub h)
  rw [sum_eq_single a,t,v] at e
  · simp only [gapLine g,diagU,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_right n,sum_const,nsmul_eq_mul,m] at e
    rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
  · intro b _ hb;rw [y b hb,mul_zero]
  simp
lemma fourHit (g : Good x) (d : N x 18=270) (hi : i ∈ C) (t : ∑ k ∈ C, gap x j k=4) (e : D x j i=18) :
    paysHit x C C i j := by
  rw [← add_sum_erase _ _ hi,gapAt18 e] at t
  have v (k : I) (hk : k ∈ C.erase i) : gap x j k≤1 := by
    have := single_le_sum (f:=gap x j) (fun v _ => gapNN g j v) hk;omega
  refine ⟨e,?_,?_⟩
  · intro k hk l;by_contra n;have := v k (mem_erase.mpr ⟨n,hk⟩);rw [gapAt18 l] at this;omega
  by_contra! h
  have l (k : I) (hk : k ∈ C.erase i) : gap x j k=0 := by
    have z := h k (mem_of_mem_erase hk);have w := v k hk
    rcases regularLengths g d j k with n|n|n|n|n
    · simp [n,gap]
    all_goals by_cases hne : j=k <;> simp [gap,hne] at w ⊢; omega
  rw [sum_eq_zero l] at t;omega

end A25.EvenCase