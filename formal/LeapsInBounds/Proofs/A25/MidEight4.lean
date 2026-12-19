import LeapsInBounds.Proofs.A25.MidHit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

def midPay (x : Code 54) (a : J) (u : ℤ) (i : I) := offCost x a u i+2*tired x i
lemma midNN (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ midPay x a u i := by
  unfold midPay;have := offNN x a u i;have := tiredNN x i;omega
lemma midHalfPrice (_g : Good x) (s : F ⊆ C) (p : C ⊆ bank x a u)
    (l : ∀ i ∈ bank x a u, deg x 18 i=5 → lapse x a u i<2)
    (h : ∀ i ∈ F, deg x 18 i=5 → lapse x a u i<2 → ∃ j ∉ bank x a u, paysHit x C F i j) :
    2*(F.card:ℤ) ≤ ∑ i ∈ C, midPay x a u i := by
  classical
  let T := F.filter fun i => deg x 18 i=5
  have y : (T.card:ℤ) ≤ ∑ v ∈ C, exit14 x a u v := by
    apply exitPaid (show T ⊆ F from filter_subset _ _);intro i hi
    obtain ⟨f,b⟩ := mem_filter.mp hi;exact h i f b (l i (p (s f)) b)
  have t : (F.card:ℤ)=(∑ i ∈ F, tired x i)+T.card := by
    have e (i : I) (_ : i ∈ F) : (1:ℤ)=tired x i+(if deg x 18 i=5 then 1 else 0) := by unfold tired;split <;> decide
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,T] using sum_congr rfl e
  have v := sum_le_sum_of_subset_of_nonneg (f:=tired x) s fun i _ _ => tiredNN x i
  have r := sum_le_sum (s:=C) (fun i _ => (exitPos x a u i).2)
  unfold midPay offCost;rw [sum_add_distrib,sum_add_distrib,← mul_sum];omega
lemma midEight (g : Good x) (low : ∀ i ∈ bank x a u, deg x 18 i=5 → lapse x a u i<2) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : lightBank x a u) (m : C.card=8) : 8 ≤ ∑ i ∈ C, midPay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t (i : I) (hi : i ∈ C) (d : deg x 18 i=5) (_ : lapse x a u i<2) : ∃ j ∉ bank x a u, paysHit x C C i j := by
      obtain ⟨j,hj,e⟩ := outer18 g (p.sub hi) d
      rw [Dsymm] at e
      exact ⟨j,hj,midFourHit g hi (eightUniform g hu p m y hj) e⟩
    have := midHalfPrice g (Subset.refl _) p.sub low t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  have := midHalfPrice (u:=u) (a:=a) g s p.sub low (fun _ hi di t => midHalfHit g di t hu p s b z hi);omega


end A25.EvenCase