import LeapsInBounds.Proofs.A25.PaidHit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

/-- In a saturated neighbourhood different tips cannot reach a common
    partner other than their centre, even when a tip reaches itself. -/
lemma nearUnique (g : Good x) {y : I} (d : deg x 18 i=5) (q : deg x 18 j=5)
    (e : D x i j=18) (t : D x i y=18) (n : k≠i)
    (v : j=k ∨ D x j k=18) (r : y=k ∨ D x y k=18) : j=y := by
  by_contra h
  have z := starClean g i d j y e t h
  rcases v with rfl|l <;> rcases r with a|b
  · exact h a.symm
  · rw [Dsymm] at b;omega
  · rw [a] at z;omega
  have := noSquare g e d q (memArms.mpr ⟨Ne.symm h,t⟩) (memArms.mpr ⟨n,l⟩);omega

lemma nearLimit (g : Good x) (d : N x 18=270) {T : Finset I} (s : T ⊆ shell x i 18)
    (h : ∀ j ∈ T, ∃ k ∈ F.erase i, j=k ∨ D x j k=18) : T.card≤(F.erase i).card := by
  classical
  choose! k f q using h
  have e (j : I) (hj : j ∈ T) : D x i j=18 := (mem_filter.mp (s hj)).2
  apply card_le_card_of_injOn k f
  intro j hj y hy a
  have t := q y hy
  rw [← a] at t
  exact nearUnique g (regular54 g d i).1 (regular54 g d j).1 (e j hj) (e y hy)
    (ne_of_mem_erase (f j hj)) (q j hj) t

def rateF (F : Finset I) (j : I) : ℤ := if j ∈ F then 1 else 2
lemma halfLine (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (s : F ⊆ C)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (v : i ∈ F ∨ i ∉ bank x a u) :
    ∑ k ∈ C, rateF F k*gap x i k=6 := by
  let W := ∑ j, w j
  have q : W*(∑ j ∈ C, rateF F j*gap x i j)=12*(∑ j, w j*gap x i j) := by
    rw [← sum_subset (f:=fun j => w j*gap x i j) (subset_univ C) (fun j _ hj => by rw [p.off hj,zero_mul]),mul_sum,mul_sum]
    apply sum_congr rfl;intro j hj;rw [← mul_assoc,← mul_assoc,z j hj,mul_comm W]
  apply mul_left_cancel₀ (show W≠0 from ne_of_gt p.mass)
  rw [q];unfold W;rcases v with hi|hi
  · have r := z i (s hi);rw [rateF,ite_eq_left hi] at r
    rw [shardInner g hu p (p.sub (s hi))];linarith only [r]
  linarith only [shardOuter g hu p hi]

end A25.EvenCase