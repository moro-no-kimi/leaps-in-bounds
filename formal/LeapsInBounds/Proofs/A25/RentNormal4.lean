import LeapsInBounds.Proofs.A25.RentHalf4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma clearNet (g : Good x) (h : ∀ j ∉ bank x a u, (∑ i ∈ C, gap x j i) ≤ 4) :
    (∑ i ∈ C, netCorner x a u i)=∑ i ∈ C, cornerPay x a u i := by
  apply sum_congr rfl;intro i hi
  have z : cut22 x a u i=0 := by
    apply cutClear;intro j hj e
    have r := (single_le_sum (f:=gap x j) (fun v _ => gapNN g j v) hi).trans (h j hj)
    rw [gapAt22 e] at r;omega
  rw [netCorner,z];ring
lemma netNormal (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (p : shard x a u C w) (c : C.card ≤ 8) : 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, netCorner x a u i) := by
  have b := cornerNormal g hu l m p c
  rcases shardGap g hu p l with d|d
  · rw [clearNet g];exact b
    intro j hj;rw [capLine g hu p (fun v _ => shardCap g hu p l v) d,ite_eq_right (fun t => hj (p.sub t)),ite_eq_right hj];decide
  have h : C.card=8 := by omega
  by_cases y : ∀ v, v≠a → vec x C v=0
  · rw [clearNet g];exact b
    intro j hj;exact (eightUniform g hu p h y hj).le
  push Not at y;obtain ⟨F,s,f,z⟩ := slightUniform g hu p l h y
  have := netHalf g hu p s h f z;omega

def exits22 (x : Code 54) (a : J) (u : ℤ) := ∑ i ∈ bank x a u, cut22 x a u i
lemma netTotal (g : Good x) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, netCorner x a u i) ≤ N x 14+2*Slack x+2*N x 20+2*N x 22-2*exits22 x a u := by
  unfold netCorner exits22;rw [sum_sub_distrib,← mul_sum]
  have := cornerTotal g a u;omega
lemma exitOne (g : Good x) (e : D x i j=22) (hi : i ∈ bank x a u) (hj : j ∉ bank x a u) :
    1 ≤ exits22 x a u := by
  rw [← cutSplit g e hj];apply single_le_sum _ hi
  intro v _;apply sum_nonneg;intro k _;unfold rent22;split;exact le_rfl;exact eNonneg _ _ _ _

end A25.EvenCase
