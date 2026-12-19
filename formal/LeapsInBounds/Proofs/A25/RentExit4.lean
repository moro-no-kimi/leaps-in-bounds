import LeapsInBounds.Proofs.A25.CashPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

def rent22 (x : Code 54) (a : J) (u : ℤ) (j i : I) : ℤ :=
  if j ∈ bank x a u then 0 else E x 22 j i
def cut22 (x : Code 54) (a : J) (u : ℤ) (i : I) := ∑ j, rent22 x a u j i
lemma gapAt22 (e : D x i j=22) : gap x i j=5 := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  rw [gap,ite_eq_right n,e];decide
lemma cutClear (t : ∀ j ∉ bank x a u, D x j i ≠ 22) : cut22 x a u i=0 := by
  apply sum_eq_zero;intro j _;unfold rent22;split
  · rfl
  exact ite_eq_right (t j (by assumption))
lemma cutPaid (g : Good x) (e : 20 ≤ D x i j) (hj : j ∈ bank x a u) : cut22 x a u i=0 := by
  apply cutClear;intro k hk t
  have p : 20 ≤ D x i k := by rw [Dsymm,t];decide
  have z : j=k := (matchEq g e).symm.trans (matchEq g p)
  exact hk (z ▸ hj)
lemma cutSplit (g : Good x) (e : D x i j=22) (hj : j ∉ bank x a u) : cut22 x a u i=1 := by
  rw [cut22,sum_eq_single_of_mem j (mem_univ j)]
  · rw [rent22,ite_eq_right hj,E,Dsymm,ite_eq_left e]
  intro k _ ne;unfold rent22;split
  · rfl
  unfold E;rw [ite_eq_right];intro h
  have p : 20 ≤ D x i k := by rw [Dsymm,h];decide
  exact ne ((matchEq g p).symm.trans (matchEq g (show 20≤D x i j by omega)))
lemma rentGap (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (s : F ⊆ C)
    (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ C) (hj : j ∉ bank x a u)
    (e : D x j i=22) : i ∈ F ∧ 1 ≤ ∑ v ∈ F, E x 14 j v := by
  let f (k : I) := rateF F k*gap x j k
  have pos (k : I) (_ : k ∈ C.erase i) : 0 ≤ f k :=
    mul_nonneg (by unfold rateF;split <;> decide) (gapNN g _ _)
  have eq : f i+(∑ k ∈ C.erase i, f k)=6 :=
    (add_sum_erase C f hi).trans (halfLine g hu p s z (.inr hj))
  have non := sum_nonneg pos
  have t : f i=rateF F i*5 := by unfold f;rw [gapAt22 e]
  have v : i ∈ F := by by_contra n;rw [rateF,ite_eq_right n] at t;omega
  rw [rateF,ite_eq_left v] at t
  refine ⟨v,?_⟩
  have h : ∃ k ∈ C.erase i, f k≠0 := by by_contra! r;rw [sum_eq_zero r] at eq;omega
  obtain ⟨k,hk,r⟩ := h
  have hf : f k=1 := by have := single_le_sum pos hk;have := pos k hk;omega
  unfold f rateF at hf;split at hf
  · rename_i m
    have n : j≠k := by rintro rfl;exact hj (p.sub (s m))
    rw [gap,ite_eq_right n] at hf
    have b := single_le_sum (f:=E x 14 j) (fun v _ => eNonneg x 14 j v) m
    have := lengths g j k n
    rwa [show E x 14 j k=1 from ite_eq_left (by omega)] at b
  omega

end A25.EvenCase