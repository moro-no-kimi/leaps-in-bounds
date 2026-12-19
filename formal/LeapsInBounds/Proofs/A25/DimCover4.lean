import LeapsInBounds.Proofs.A25.DimSite4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma oppositeCount (g : Good x) (d : deg x 18 i=4) : (∑ a, opposite4 x i a) ≤ 3 := by
  have z := (shell_card x i 18).trans d
  have r (a : J) (_ : a ∈ univ) : 1+8*opposite4 x i a ≤ (1*X x i a+vec x (shell x i 18) a)^2 := by
    unfold opposite4;split
    · rename_i v;change _ ≤ (1*X x i a+Y x i a)^2
      rw [v];rcases Xpm x i a with e|e <;> rw [e] <;> decide
    have y := vecParity x (shell x i 18) a
    rw [mul_zero,add_zero];apply sq_ge_one_of_odd
    rcases Xpm x i a with e|e <;> rw [e] <;> omega
  have lim := (sum_le_sum r).trans (starSOS g i _ (Subset.refl _) 1 (by omega)).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,z] at lim;norm_num at lim;omega
lemma oddSite (x : Code 54) (a : J) (h : ev x a=1) : ∃ u : ℤ, (u=1 ∨ u= -1) ∧ 28 ≤ (bank x a u).card := by
  have t := s_eq x a;unfold ev at h
  by_cases v : 0<s x a
  · exact ⟨1,.inl rfl,by have := bankSize (u:=1) x a (.inl rfl);omega⟩
  exact ⟨-1,.inr rfl,by have := bankSize (u:= -1) x a (.inr rfl);omega⟩
lemma dimCover (g : Good x) (d : ∀ i, 2 ≤ deg x 18 i) (f : J → ℤ) (nn : ∀ a, 0 ≤ f a)
    (h : ∀ a u, u=1 ∨ u= -1 → 28 ≤ (bank x a u).card → lightBank x a u → 1 ≤ f a) :
    parityCount x ≤ (270-N x 18)+∑ a, f a := by
  have y (a : J) (_ : a ∈ univ) : ev x a ≤ (∑ i, blind x i a)+f a := by
    have z := sum_nonneg (s:=univ) fun i _ => blindNN x i a
    rcases classVal x a with e|e
    · rw [e];exact add_nonneg z (nn a)
    obtain ⟨u,hu,m⟩ := oddSite x a e
    rw [e];by_cases l : lightBank x a u
    · exact le_add_of_nonneg_of_le z (h a u hu m l)
    unfold lightBank at l;push Not at l
    obtain ⟨i,hi,r⟩ := l
    have b := single_le_sum (s:=univ) (f:=fun i => blind x i a) (fun i _ => blindNN x i a) (mem_univ i)
    rw [blindTip hi r] at b;exact le_add_of_le_of_nonneg b (nn a)
  have v := sum_le_sum y;rw [sum_add_distrib,sum_comm] at v
  have t := sum_le_sum (s:=univ) fun i _ => blindCount g (d i);rw [deficitSum4] at t
  exact v.trans (add_le_add_left t _)

end A25.EvenCase
