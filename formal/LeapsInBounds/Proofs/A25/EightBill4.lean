import LeapsInBounds.Proofs.A25.WeakHit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

def tally (x : Code 54) (a : J) (u : ℤ) (i : I) := ticketBill x a u i+deficit x i+lapse x a u i
lemma defPos4 (g : Good x) (i : I) : 0 ≤ deficit x i := by unfold deficit;have := cap18 g i;omega
lemma billPos (g : Good x) (a : J) (u : ℤ) (i : I) :
    0 ≤ ticketBill x a u i ∧ ticketBill x a u i ≤ tally x a u i := by
  have := lapseNN x a u i;have := deg_nn x 14 i;have := defPos4 g i;have := (exitPos x a u i).1
  unfold tally ticketBill;unfold exit14 at *;omega
lemma payTally (g : Good x) (s : F ⊆ C)
    (h : ∀ i ∈ F, deg x 18 i=5 → lapse x a u i<2 → ∃ j ∉ bank x a u, paysHit x C F i j) :
    2*(F.card:ℤ) ≤ ∑ i ∈ C, tally x a u i := by
  classical
  let T := F.filter fun i => deg x 18 i=5 ∧ lapse x a u i<2
  have p : (T.card:ℤ) ≤ ∑ i ∈ C, exit14 x a u i := by
    apply exitPaid (show T ⊆ F from filter_subset _ _);intro i hi
    obtain ⟨f,b,t⟩ := mem_filter.mp hi;exact h i f b t
  have q (i : I) (hi : i ∈ F) : (2:ℤ) ≤ 2*deficit x i+lapse x a u i+(if i ∈ T then 2 else 0) := by
    have := cap18 g i;have := lapseNN x a u i
    unfold deficit;simp only [T,mem_filter,hi,true_and];split <;> omega
  have r := sum_le_sum q
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show T ⊆ F from filter_subset _ _),sum_const,nsmul_eq_mul] at r
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun i => 2*deficit x i+lapse x a u i) s
    (fun i _ _ => add_nonneg (mul_nonneg (by decide) (defPos4 g i)) (lapseNN _ _ _ _))
  have y (i : I) (_ : i ∈ C) :
      2*deficit x i+lapse x a u i+2*exit14 x a u i ≤ tally x a u i := by
    have := (exitPos x a u i).2;unfold tally ticketBill;unfold exit14 at *;omega
  have t := sum_le_sum y;rw [sum_add_distrib,← mul_sum] at t;linarith only [t,p,r,z]

theorem eightBill (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : lightBank x a u) (m : C.card=8) : 8 ≤ ∑ i ∈ C, tally x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t (i : I) (hi : i ∈ C) (d : deg x 18 i=5) (_ : lapse x a u i<2) : ∃ j ∉ bank x a u, paysHit x C C i j := by
      obtain ⟨j,hj,e⟩ := outer18 g (p.sub hi) d
      rw [Dsymm] at e
      exact ⟨j,hj,weakFourHit g short hi (eightUniform g hu p m y hj) e⟩
    have := payTally g (Subset.refl _) t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  have := payTally (u:=u) (a:=a) g s (fun _ hi di t => weakHalfHit g short di t hu p s b z hi);omega

end A25.EvenCase