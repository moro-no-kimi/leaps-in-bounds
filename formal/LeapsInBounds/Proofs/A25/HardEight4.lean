import LeapsInBounds.Proofs.A25.HardHalf4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma hardHalfPrice (_g : Good x) (s : F ⊆ C) (_p : C ⊆ bank x a u)
    (h : ∀ i ∈ F, deg x 18 i=5 → ∃ j ∉ bank x a u, paysHit x C F i j) :
    2*(F.card:ℤ) ≤ ∑ i ∈ C, midPay x a u i := by
  classical
  let T := F.filter fun i => deg x 18 i=5
  have y : (T.card:ℤ) ≤ ∑ v ∈ C, exit14 x a u v := by
    apply exitPaid (show T ⊆ F from filter_subset _ _);intro i hi
    obtain ⟨f,b⟩ := mem_filter.mp hi;exact h i f b
  have t : (F.card:ℤ)=(∑ i ∈ F, tired x i)+T.card := by
    have e (i : I) (_ : i ∈ F) : (1:ℤ)=tired x i+(if deg x 18 i=5 then 1 else 0) := by unfold tired;split <;> decide
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,T] using sum_congr rfl e
  have v := sum_le_sum_of_subset_of_nonneg (f:=tired x) s fun i _ _ => tiredNN x i
  have r := sum_le_sum (s:=C) (fun i _ => (exitPos x a u i).2)
  unfold midPay offCost;rw [sum_add_distrib,sum_add_distrib,← mul_sum];omega
lemma hardEight (g : Good x) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : lightBank x a u) (m : C.card=8) : 8 ≤ ∑ i ∈ C, midPay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t (i : I) (hi : i ∈ C) (d : deg x 18 i=5) : ∃ j ∉ bank x a u, paysHit x C C i j := by
      obtain ⟨j,hj,e⟩ := outer18 g (p.sub hi) d
      rw [Dsymm] at e
      exact ⟨j,hj,midFourHit g hi (eightUniform g hu p m y hj) e⟩
    have := hardHalfPrice g (Subset.refl _) p.sub t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  have := hardHalfPrice (u:=u) (a:=a) g s p.sub (fun _ hi di => hardHalfHit g di hu p s b z hi);omega


lemma hardNormal (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (p : shard x a u C w) (c : C.card ≤ 8) : 16 ≤ (C.card:ℤ)+(∑ i ∈ C, midPay x a u i) := by
  rcases shardGap g hu p l with d|d
  · have h := (midSix g hu p l d m).1.trans (sum_le_sum (fun i _ => sixLe x a u i));omega
  have := hardEight g hu p l (by omega);omega


end A25.EvenCase
