import LeapsInBounds.Proofs.A25.Glass4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma oddProjection (x : Code 54) (hu : u=1 ∨ u= -1) (sub : F ⊆ bank x a u) (odd : (F.card:ℤ)%2=1) :
    (F.card:ℤ)^2+24 ≤ ∑ b, vec x F b^2 := by
  have r (b : J) (_ : b ∈ univ) : 1+(if a=b then (F.card:ℤ)^2-1 else 0) ≤ vec x F b^2 := by
    split
    · rename_i h;subst b
      have v : vec x F a=(F.card:ℤ)*u := by
        unfold vec;rw [sum_congr rfl (fun i hi => onBank.mp (sub hi)),sum_const,nsmul_eq_mul]
      rw [v];rcases hu with rfl|rfl <;> ring_nf <;> omega
    rw [add_zero];apply sq_ge_one_of_odd;rw [vecParity,odd]
  have h := sum_le_sum r
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true] at h;omega
lemma glassEven (g : Good x) (h : missing x=0) (k : parityCount x≤11)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (p : shard x a u C w) : (C.card:ℤ)%2=0 := by
  let F := bank x a u \ C
  have sz : (F.card:ℤ)+(C.card:ℤ)=28 := by
    have z := card_le_card p.sub;unfold F;rw [card_sdiff_of_subset p.sub];omega
  have l : F ⊆ bank x a u := sdiff_subset
  have e : (∑ b, vec x F b*vec x C b)=(F.card:ℤ)*(C.card:ℤ) := by
    rw [crossVec]
    have y (i : I) (hi : i ∈ F) (j : I) (hj : j ∈ C) : dot x i j=1 := by
      have n := (mem_sdiff.mp hi).2
      have ne : i≠j := by rintro rfl;exact n hj
      simp [gapLine g,diagU,ne,shardWall g hu p (l hi) n hj]
    simp only [sum_congr rfl (fun i hi => sum_congr rfl (y i hi)),sum_const,nsmul_eq_mul,mul_one]
  have z (b : J) : vec x (bank x a u) b=vec x F b+vec x C b := (sum_sdiff p.sub).symm
  by_contra n
  have y := oddProjection x hu l (by omega);have r := oddProjection x hu p.sub (by omega)
  have q := projectionTop g h hu m
  simp only [z,add_sq,sum_add_distrib,mul_assoc,← mul_sum] at q
  nlinarith only [q,y,r,e,k,congrArg (fun t : ℤ => t^2) sz]

end A25.EvenCase
