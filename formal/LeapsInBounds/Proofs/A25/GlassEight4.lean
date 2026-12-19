import LeapsInBounds.Proofs.A25.GlassEven4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma glassShape (g : Good x) (_hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j)
    (m : C.card=8) (y : ∃ c, c≠a ∧ vec x C c≠0) :
    ∃ F ⊆ C, F.card=4 ∧ ∀ i ∈ C, 12*w i=(if i ∈ F then (1:ℤ) else 2)*(∑ j, w j) := by
  let W := ∑ j, w j
  let f (i : I) := W-6*w i
  let F := C.filter fun i => 0<f i
  have sub : F ⊆ C := filter_subset _ _
  have rng (i : I) (hi : i ∈ F) : 0<f i ∧ f i<W := by
    have h := (mem_filter.mp hi).2;have := p.pos (sub hi);unfold f at *;omega
  have r (i : I) (hi : i ∈ C) (n : i ∉ F) : f i=0 := by
    have t : ¬0<f i := fun e => n (mem_filter.mpr ⟨hi,e⟩)
    have := l i hi;unfold f W at *;omega
  have wt : (∑ i ∈ F, f i)=2*W := by
    rw [sum_subset sub r];unfold f;rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,shardSum p,m];unfold W;ring
  have e (c : J) (n : c≠a) : (∑ i ∈ C, w i*X x i c)=0 := by
    rw [sum_subset (subset_univ C) (fun i _ hi => by rw [p.off hi,zero_mul])];exact p.z c n
  have eq (c : J) (n : c≠a) : (∑ i ∈ F, f i*X x i c)=W*vec x C c := by
    rw [sum_subset sub (fun i hi h => by rw [r i hi h,zero_mul])]
    simp only [f,vec,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,e c n,mul_zero,sub_zero]
  have pos : 0<W := p.mass
  have bal (c : J) (i : I) (hi : i ∈ F) (j : I) (hj : j ∈ F) (n : X x i c≠X x j c) :
      (∑ i ∈ F, f i*X x i c)=0 := by
    have na : c≠a := by rintro rfl;exact n ((onBank.mp (p.sub (sub hi))).trans (onBank.mp (p.sub (sub hj))).symm)
    have h (k : I) (hk : k ∈ F) (s : ℤ) (hs : s=1 ∨ s= -1) (ne : X x k c ≠ s) : s*vec x C c<2 := by
      have row (v : I) (hv : v ∈ F) : 0 ≤ f v-s*(f v*X x v c) := by
        have := (rng v hv).1;rcases hs with rfl|rfl <;> rcases Xpm x v c with t|t <;> rw [t] <;> omega
      have t := single_le_sum row hk;rw [sum_sub_distrib,← mul_sum,wt,eq c na] at t
      have u : 0<f k-s*(f k*X x k c) := by
        have := (rng k hk).1;rcases hs with rfl|rfl <;> rcases Xpm x k c with b|b <;> rw [b] at ne ⊢ <;> omega
      apply lt_of_mul_lt_mul_left _ pos.le;linarith only [u,t]
    have v := vecParity x C c;rw [m] at v
    have q (s : ℤ) (hs : s=1 ∨ s= -1) : s*vec x C c<2 := by
      by_cases t : X x i c=s
      · exact h j hj s hs (by omega)
      exact h i hi s hs t
    have := q 1 (.inl rfl);have := q (-1) (.inr rfl)
    rw [eq c na,show vec x C c=0 by omega,mul_zero]
  obtain ⟨b,ne,t⟩ := y
  have fx (i : I) (hi : i ∈ F) (j : I) (hj : j ∈ F) : X x i a=X x j a ∧ X x i b=X x j b := by
    refine ⟨(onBank.mp (p.sub (sub hi))).trans (onBank.mp (p.sub (sub hj))).symm,?_⟩
    by_contra h;have v := bal b i hi j hj h;rw [eq b ne] at v;exact mul_ne_zero pos.ne' t v
  have small : F.card ≤ 5 := by
    by_contra! big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<F.card by omega)
    have lo (j : I) (_ : j ∈ C) : 0 ≤ w j+w j*X x j b*X x i b := by
      have := p.nn j;rcases Xpm x j b with h|h <;> rcases Xpm x i b with z|z <;> rw [h,z] <;> omega
    have s := sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => lo j hj)
    have val (j : I) (hj : j ∈ F) : w j+w j*X x j b*X x i b=2*w j := by
      rw [(fx j hj i hi).2,mul_assoc,← sq,Xsq];ring
    rw [sum_congr rfl val,← mul_sum,sum_add_distrib,← sum_mul,e b ne,shardSum p] at s
    unfold f at wt;rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at wt
    have := mul_le_mul_of_nonneg_right (show (6:ℤ)≤F.card by omega) pos.le
    change 2*(∑ j ∈ F, w j)≤W+0*X x i b at s;omega
  have thin : thinSet x a b F f W := ⟨ne,pos,rng,wt,small,fx,bal⟩
  obtain ⟨sz,z⟩ := thin.halves g
  refine ⟨F,sub,sz,?_⟩;intro i hi;split
  · rename_i h;have := z i h;unfold f W at this;omega
  rename_i h;have := r i hi h;unfold f W at this;omega
lemma glassEight (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) (m : C.card=8) : 16 ≤ ∑ i ∈ C, bluePay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t := richBill g hu p (Subset.refl _) (fun _ hi di => uniformPayments g di hu p m y hi)
    have v (i : I) (_ : i ∈ C) : shardPay x a u i ≤ 2*bluePay x a u i := by
      have := bluePos g a u i;unfold shardPay bluePay at *;omega
    have r := sum_le_sum v;rw [← mul_sum] at r;rw [m] at t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := glassShape g hu p l m y
  exact blueHalf g hu p s m b z y

end A25.EvenCase