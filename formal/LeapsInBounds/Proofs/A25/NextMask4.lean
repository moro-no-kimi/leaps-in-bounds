import LeapsInBounds.Proofs.A25.NextStart4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma blockedPair (g : Good x) (e : 20 ≤ D x i j) (hi : i ∈ bank x a u)
    (t : ∀ v ∉ bank x a u, D x i v < 18) : deg x 18 i=0 ∧ x i a=x j a := by
  have hj : j ∈ bank x a u := by by_contra r;have := t j r;omega
  constructor
  · apply sum_eq_zero;intro l _;unfold E;split
    · rename_i h
      have hl : l ∈ bank x a u := by by_contra r;have := t l r;omega
      have ne : j≠l := by rintro rfl;omega
      have := rim hi hj hl;have := g j l ne;omega
    rfl
  have y := (onBank.mp hi).trans (onBank.mp hj).symm
  unfold X at y;cases h : x i a <;> cases q : x j a <;> simp [h,q,sg,bit] at y ⊢

lemma nextMask (g : Good x) (n : N x 18=262) (e : D x i j=20) (a : J) (_ : a ∈ univ) :
    ev x a ≤ (if deg x 18 i+deg x 18 j ≤ 3 then (if x i a=x j a then ev x a else 0) else 0)+
      ∑ v ∈ ({i,j} : Finset I)ᶜ, blind x v a := by
  have b := sum_nonneg (s:=({i,j} : Finset I)ᶜ) (fun v _ => blindNN x v a)
  rcases classVal x a with h|h
  · rw [h];split_ifs <;> omega
  obtain ⟨u,hu,m,_⟩ := midActive g a h
  have bad := nextDark g n e hu m;unfold lightBank at bad;push Not at bad
  obtain ⟨v,hv,t⟩ := bad
  have f : D x j i=20 := by rw [Dsymm,e]
  have := (biasedFar g e).1;have := (biasedFar g f).1
  by_cases p : v=i
  · subst v;obtain ⟨d,z⟩ := blockedPair g e.ge hv t;rw [ite_eq_left (by omega),ite_eq_left z];omega
  by_cases q : v=j
  · subst v;obtain ⟨d,z⟩ := blockedPair g f.ge hv t;rw [ite_eq_left (by omega),ite_eq_left z.symm];omega
  have r := single_le_sum (f:=fun v => blind x v a) (fun v _ => blindNN x v a)
    (show v ∈ ({i,j} : Finset I)ᶜ by simp [p,q])
  rw [blindTip hv t] at r;split_ifs <;> omega

lemma nextFive (g : Good x) (n : N x 18=262) (e : D x i j=20) :
    parityCount x=5 ∧ deg x 18 i+deg x 18 j ≤ 3 := by
  have t := (nextTotal g n e).2.1
  have d := (nextTotal g n e).1
  have h (v : I) (hv : v ∈ ({i,j} : Finset I)ᶜ) : (∑ a,blind x v a) ≤ deficit x v := by
    have z := single_le_sum (f:=deficit x) (fun r _ => defPos4 g r) hv
    rw [t] at z;exact blindCount g (by unfold deficit at z;omega)
  have z := sum_le_sum h;rw [t] at z
  have y := sum_le_sum (nextMask g n e);rw [sum_add_distrib,sum_comm (s:=univ) (t:=({i,j} : Finset I)ᶜ)] at y
  have b := activeRange g
  by_cases r : deg x 18 i+deg x 18 j ≤ 3
  · simp only [ite_eq_left r,← sum_filter] at y
    change parityCount x ≤ activeSame x i j+_ at y
    have := activeSameBound x i j;omega
  simp only [ite_eq_right r,sum_const_zero,zero_add] at y
  change parityCount x ≤ _ at y;omega

end A25.EvenCase