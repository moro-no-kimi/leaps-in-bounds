import LeapsInBounds.Proofs.A25.MidStart4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midMask (g : Good x) (n : N x 18=264) (e : D x i j=20) (a : J) (u : ℤ)
    (_hu : u=1 ∨ u= -1) (dim : ¬lightBank x a u) :
    ∃ v ∈ ({i,j} : Finset I)ᶜ, deg x 18 v=4 ∧ blind x v a=1 := by
  unfold lightBank at dim;push Not at dim;obtain ⟨v,hv,t⟩ := dim
  have b := blindTip hv t;have d := blindCap g b
  have h0 := (midTotal g n e).1
  have q {k z : I} (f : D x k z=20) (dk : 0 < deg x 18 k) : v≠k := by
    rintro rfl
    have hz : z ∈ bank x a u := by by_contra r;have := t z r;omega
    have y : deg x 18 v=0 := by
      apply sum_eq_zero;intro l _;unfold E;split
      · rename_i h
        have hl : l ∈ bank x a u := by by_contra r;have := t l r;omega
        have ne : z≠l := by rintro rfl;omega
        have := rim hv hz hl;have := g z l ne;omega
      rfl
    omega
  have f : D x j i=20 := by rw [Dsymm,e]
  have := (biasedFar g e).1;have := (biasedFar g f).1
  have v0 : v ∈ ({i,j} : Finset I)ᶜ := by simp [q e (by omega),q f (by omega)]
  have h := single_le_sum (f:=deficit x) (fun r _ => defPos4 g r) v0
  rw [(midTotal g n e).2.1] at h
  exact ⟨v,v0,by unfold deficit at h;omega,b⟩

lemma midDark (g : Good x) (n : N x 18=264) (e : D x i j=20) (a b : J) (u v : ℤ)
    (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) (na : ¬lightBank x a u) (nb : ¬lightBank x b v) : a=b := by
  obtain ⟨k,hk,dk,tk⟩ := midMask g n e a u hu na
  obtain ⟨z,hz,dz,tz⟩ := midMask g n e b v hv nb
  have t : k=z := by
    by_contra neq
    have sub : ({k,z} : Finset I) ⊆ ({i,j} : Finset I)ᶜ := by exact insert_subset_iff.mpr ⟨hk,singleton_subset_iff.mpr hz⟩
    have w := sum_le_sum_of_subset_of_nonneg (f:=deficit x) sub (fun r _ _ => defPos4 g r)
    rw [sum_pair neq,(midTotal g n e).2.1] at w;have := fiveTips20 g e;unfold deficit at w;omega
  subst z;by_contra neq
  have w := sum_le_sum_of_subset_of_nonneg (f:=blind x k) (subset_univ ({a,b} : Finset J)) (fun z _ _ => blindNN x k z)
  rw [sum_pair neq,tk,tz] at w;have := blindOne g (i:=k) (by omega);omega

lemma midLow (g : Good x) (n : N x 18=264) (e : D x i j=20)
    (h : deg x 18 i+deg x 18 j=4 ∨ (i ∈ bank x a u ∧ j ∈ bank x a u))
    (v : I) (_ : v ∈ bank x a u) (_d : deg x 18 v=5) : lapse x a u v<2 := by
  let T : Finset I := {i,j}
  have r (z : I) (hz : z ∈ (bank x a u)ᶜ) :
      (if deg x 18 z=5 then (0:ℤ) else E x 18 v z) ≤
        (if z ∈ T then E x 18 v z else 0)+(if z ∈ Tᶜ then deficit x z else 0) := by
    have := defPos4 g z;have := cap18 g z;unfold deficit E;split_ifs <;> simp_all only [mem_compl,not_not] <;> omega
  have y := sum_le_sum r
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun k => (if k ∈ T then E x 18 v k else 0)+(if k ∈ Tᶜ then deficit x k else 0))
    (subset_univ (bank x a u)ᶜ) (fun k _ _ => by have := eNonneg x 18 v k;have := defPos4 g k;split_ifs <;> omega)
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have l := y.trans z
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter] at l
  unfold T at l;rw [sum_pair ne,(midTotal g n e).2.1] at l
  unfold lapse
  rcases h with h|⟨p,q⟩
  · have := perimeter x v i j;unfold E at l ⊢;split_ifs at l <;> omega
  have zero : (∑ k ∈ (bank x a u)ᶜ, if k ∈ T then E x 18 v k else 0)=0 := by
    apply sum_eq_zero;intro k hk;rw [ite_eq_right];intro ht
    rcases (show k=i ∨ k=j by simpa [T] using ht) with rfl|rfl <;> simp_all only [mem_compl,not_true_eq_false]
  rw [sum_add_distrib,zero,zero_add,← sum_filter] at y
  have sub : ((bank x a u)ᶜ.filter fun k => k ∈ Tᶜ) ⊆ Tᶜ := fun k hk => (mem_filter.mp hk).2
  have o := y.trans (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => defPos4 g k))
  unfold T at o;rw [(midTotal g n e).2.1] at o;have := fiveTips20 g e;omega

end A25.EvenCase