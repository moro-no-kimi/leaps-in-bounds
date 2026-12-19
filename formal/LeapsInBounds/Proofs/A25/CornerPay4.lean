import LeapsInBounds.Proofs.A25.CornerMirror4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

/-- A far mate on this side lets the row reuse its own 14-edges. -/
noncomputable def surcharge (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  if 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u then max 0 (4-deg x 14 i) else 4*tired x i
noncomputable def cornerPay (x : Code 54) (a : J) (u : ℤ) (i : I) := offCost x a u i+surcharge x a u i
lemma cornerCost (g : Good x) (a : J) (u : ℤ) (i : I) :
    0 ≤ surcharge x a u i ∧ sixPay x a u i ≤ cornerPay x a u i ∧
    4*tired x i ≤ cornerPay x a u i := by
  have := offNN x a u i;have := (exitPos x a u i).1
  by_cases h : 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
  · unfold sixPay cornerPay surcharge;rw [ite_eq_left h,(farTired g h.1).1,(farTired g h.1).2];unfold offCost at *;omega
  unfold sixPay cornerPay surcharge;rw [ite_eq_right h];unfold residualD tired;split_ifs <;> omega
lemma cornerNN (g : Good x) (a : J) (u : ℤ) (i : I) : 0 ≤ cornerPay x a u i :=
  (sixNN x a u i).trans (cornerCost g a u i).2.1
lemma cornerHalf (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) :
    16 ≤ ∑ i ∈ C, cornerPay x a u i := by
  by_cases b : ∃ i ∈ F, 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
  · obtain ⟨i,hi,e,t⟩ := b
    have y := cornersFar g hu p s m c z hi t e
    have l := (sum_le_sum (s:=F) fun v _ => (cornerCost g a u v).2.2).trans
      (sum_le_sum_of_subset_of_nonneg s fun v _ _ => cornerNN g a u v)
    rw [← mul_sum,sum_congr rfl y,sum_const,nsmul_eq_mul,c] at l;exact l
  push Not at b
  have r (i : I) (hi : i ∈ F) : 4*tired x i=surcharge x a u i := by
    unfold surcharge;rw [ite_eq_right (fun q => b i hi q.1 q.2)]
  have l := payDouble x F (fun _ hi di => twoPayments g di hu p s c z hi)
  have := offDouble g hu p s
  have t := sum_le_sum_of_subset_of_nonneg (f:=surcharge x a u) s fun i _ _ => (cornerCost g a u i).1
  rw [← sum_congr rfl r,← mul_sum] at t
  rw [c] at l;unfold cornerPay;rw [sum_add_distrib];omega

lemma cornerEight (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : lightBank x a u) (m : C.card=8) : 16 ≤ ∑ i ∈ C, cornerPay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t := richBill g hu p (Subset.refl _) (fun _ hi di => uniformPayments g di hu p m y hi)
    have v (i : I) (_ : i ∈ C) : shardPay x a u i ≤ 2*cornerPay x a u i := by
      have := cornerCost g a u i;unfold shardPay cornerPay at *;omega
    have r := sum_le_sum v;rw [← mul_sum] at r;rw [m] at t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  exact cornerHalf g hu p s m b z

lemma cornerNormal (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (p : shard x a u C w) (c : C.card ≤ 8) : 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, cornerPay x a u i) := by
  rcases shardGap g hu p l with d|d
  · have h := (midSix g hu p l d m).1.trans (sum_le_sum fun v _ => (cornerCost g a u v).2.1);omega
  have := cornerEight g hu p l (by omega);omega

end A25.EvenCase