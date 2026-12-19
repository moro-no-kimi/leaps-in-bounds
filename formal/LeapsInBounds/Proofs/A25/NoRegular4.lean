import LeapsInBounds.Proofs.A25.SoloTip4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma halfHit (g : Good x) (d : N x 18=270) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (b : F.card=4) (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) :
    ∃ j, paysHit x C F i j := by
  obtain ⟨j,hj,e,t⟩ := soloTip g d hu p s b z hi
  rw [Dsymm] at e
  refine ⟨j,e,t,?_⟩
  have l := halfLine g hu p s z (.inr hj)
  rw [← add_sum_erase _ _ (s hi),show rateF F i=1 by simp [rateF,hi],gapAt18 e] at l
  by_contra! h
  have even (k : I) (hk : k ∈ C.erase i) : 2 ∣ rateF F k*gap x j k := by
    by_cases a : k ∈ F
    · have b := h k (s a)
      have c : D x j k≠18 := fun r => ne_of_mem_erase hk (t k a r)
      have n : j≠k := by rintro rfl;exact hj (p.sub (s a))
      have l : D x j k=12 ∨ D x j k=16 := by rcases regularLengths g d j k with v|v|v|v|v <;> tauto
      rw [rateF,ite_eq_left a,one_mul,gap,ite_eq_right n]
      rcases l with v|v <;> rw [v] <;> decide
    rw [rateF,ite_eq_right a];exact dvd_mul_right _ _
  have := dvd_sum even;omega

/-- The saturated five-regular distance-18 graph is impossible, independently
    of any fan enumeration and with no assumptions on the column Gram. -/
theorem noRegular (g : Good x) : N x 18 ≠ 270 := by
  intro d
  obtain ⟨a,u,C,w,hu,_,_,p,m,cost⟩ := cheapEight g d
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t (i : I) (hi : i ∈ C) : ∃ j, paysHit x C C i j := by
      obtain ⟨j,hj,e⟩ := outer18 g (p.sub hi) (regular54 g d i).1
      rw [Dsymm] at e
      exact ⟨j,fourHit g d hi (eightUniform g hu p m y hj) e⟩
    have := manyPaid x C C t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p (regularLight g d a u) m y
  have := manyPaid x C F (fun _ hi => halfHit g d hu p s b z hi);omega

end A25.EvenCase