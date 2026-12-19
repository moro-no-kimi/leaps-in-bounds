import LeapsInBounds.Proofs.A25.MirrorMark4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

noncomputable def blueFee (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  if 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u then 2 else 4*tired x i
noncomputable def bluePay (x : Code 54) (a : J) (u : ℤ) (i : I) := offCost x a u i+blueFee x a u i
lemma bluePos (g : Good x) (a : J) (u : ℤ) (i : I) :
    2*tired x i ≤ blueFee x a u i ∧ sixPay x a u i ≤ bluePay x a u i ∧
    0 ≤ bluePay x a u i ∧ 0 ≤ blueFee x a u i ∧ shardPay x a u i ≤ 2*bluePay x a u i := by
  have := offNN x a u i;have := farTired g (i:=i) (j:=mate x i)
  unfold bluePay blueFee sixPay shardPay residualD tired at *;split_ifs <;> omega
lemma blueHalf (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (m : C.card=8) (c : F.card=4)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) :
    (∃ v, v≠a ∧ vec x C v≠0) → 16 ≤ ∑ i ∈ C, bluePay x a u i := by
  intro y0
  by_cases b : ∃ i ∈ F, 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
  · obtain ⟨i,hi,e,t⟩ := b
    have y := cornersFar g hu p s m c z hi t e
    have r (k : I) (hk : k ∈ F) : 1 ≤ ∑ j ∈ Fᶜ, E x 14 j k := by
      obtain ⟨j,hj,d⟩ := mirrorMates g hu p s m c z hi t e k hk
      exact mirrorMark g hu p s m c z hk hj y0 d
    have v := sum_le_sum r;rw [sum_const,nsmul_eq_mul,c,sum_comm] at v
    have h := offDouble g hu p s
    have l := (sum_le_sum (s:=F) fun k _ => (bluePos g a u k).1).trans
      (sum_le_sum_of_subset_of_nonneg s fun v _ _ => (bluePos g a u v).2.2.2.1)
    rw [← mul_sum,sum_congr rfl y,sum_const,nsmul_eq_mul,c] at l
    unfold bluePay;rw [sum_add_distrib];omega
  push Not at b
  have r (i : I) (hi : i ∈ F) : 4*tired x i=blueFee x a u i := by
    unfold blueFee;rw [ite_eq_right (fun q => b i hi q.1 q.2)]
  have l := payDouble x F (fun _ hi di => twoPayments g di hu p s c z hi)
  have := offDouble g hu p s
  have t := sum_le_sum_of_subset_of_nonneg (f:=blueFee x a u) s fun i _ _ => (bluePos g a u i).2.2.2.1
  rw [← sum_congr rfl r,← mul_sum] at t
  rw [c] at l;unfold bluePay;rw [sum_add_distrib];omega
lemma blueEight (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : lightBank x a u) (m : C.card=8) : 16 ≤ ∑ i ∈ C, bluePay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have t := richBill g hu p (Subset.refl _) (fun _ hi di => uniformPayments g di hu p m y hi)
    have v (i : I) (_ : i ∈ C) : shardPay x a u i ≤ 2*bluePay x a u i := by
      have := bluePos g a u i;unfold shardPay bluePay at *;omega
    have r := sum_le_sum v;rw [← mul_sum] at r;rw [m] at t;omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  exact blueHalf g hu p s m b z y

lemma blueNormal (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (p : shard x a u C w) (c : C.card ≤ 8) : 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, bluePay x a u i) := by
  rcases shardGap g hu p l with d|d
  · have h := (midSix g hu p l d m).1.trans (sum_le_sum fun v _ => (bluePos g a u v).2.1);omega
  have := blueEight g hu p l (by omega);omega

end A25.EvenCase