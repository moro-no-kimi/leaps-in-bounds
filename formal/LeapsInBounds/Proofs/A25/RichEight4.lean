import LeapsInBounds.Proofs.A25.DoubleBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

def shardPay (x : Code 54) (a : J) (u : ℤ) (i : I) := offCost x a u i + 4*tired x i
lemma richNN (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ shardPay x a u i := by
  unfold shardPay;have := offNN x a u i;have := tiredNN x i;omega
lemma richBill (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (s : F ⊆ C)
    (h : ∀ i ∈ F, deg x 18 i=5 → ∀ y : I, ∃ j ∈ Fᶜ, j≠y ∧ paysHit x F F i j) :
    4*(F.card:ℤ) ≤ ∑ i ∈ C, shardPay x a u i := by
  have := payDouble x F h;have := offDouble g hu p s
  have := sum_le_sum_of_subset_of_nonneg (f:=tired x) s (fun i _ _ => tiredNN x i)
  unfold shardPay;rw [sum_add_distrib,← mul_sum];omega
lemma richEight (g : Good x) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : lightBank x a u) (m : C.card=8) : 16 ≤ ∑ i ∈ C, shardPay x a u i := by
  by_cases y : ∀ c, c≠a → vec x C c=0
  · have := richBill g hu p (Subset.refl _) (fun _ hi di => uniformPayments g di hu p m y hi);omega
  push Not at y
  obtain ⟨F,s,b,z⟩ := slightUniform g hu p l m y
  have := richBill g hu p s (fun _ hi di => twoPayments g di hu p s b z hi);omega
lemma richNormal (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (p : shard x a u C w) (c : C.card ≤ 8) : 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, shardPay x a u i) := by
  rcases shardGap g hu p l with d|d
  · have t (v : I) (_ : v ∈ C) : sixPay x a u v ≤ shardPay x a u v := by
      have := sixLe x a u v;have := tiredNN x v;unfold midPay shardPay at *;omega
    have h := (midSix g hu p l d m).1.trans (sum_le_sum t);omega
  have := richEight g hu p l (by omega);omega

end A25.EvenCase