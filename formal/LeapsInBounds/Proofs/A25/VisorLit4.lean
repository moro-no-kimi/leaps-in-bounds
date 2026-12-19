import LeapsInBounds.Proofs.A25.Loose4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma visorLit (g : Good x) (r t : ℤ) (hr : 0 ≤ r)
    (p : ∀ a, ev x a=1 → 2*t ≤ ∑ v, visor x r v a) :
    2*t*parityCount x ≤ 2*(Lit x+5*(∑ v, zen x v))+3*r*N x 22 := by
  have h (a : J) (_ : a ∈ univ) : 2*t*ev x a+2*(∑ v, ray x v a) ≤
      (∑ v, visor x r v a)+2*(∑ v, ev x a*ray x v a) := by
    rcases classVal x a with z|z
    · have le (v : I) (_ : v ∈ univ) : 2*ray x v a ≤ visor x r v a := by
        have q : 0 ≤ Z x v (mate x v) a := by unfold Z;split <;> decide
        have s := add_nonneg (mul_nonneg (by decide : (0:ℤ)≤2) (zenNN x v)) (mul_nonneg hr (deg_nn x 22 v))
        exact le_add_of_nonneg_right (mul_nonneg s q)
      simp only [z,mul_zero,zero_add,zero_mul,sum_const_zero,add_zero];rw [mul_sum];exact sum_le_sum le
    simp only [z,mul_one,one_mul];exact add_le_add_left (p a z) _
  have v := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,visorTotal g,
    sum_comm (f:=fun a i => ray x i a),sum_comm (f:=fun a i => ev x a*ray x i a)] at v
  unfold parityCount Lit;unfold rays at v;omega
lemma litMulti (g : Good x) {t : ℤ} (p : darkNeed x t) :
    2*t*parityCount x ≤ 2*(Lit x+5*(∑ v, zen x v))+6*N x 22 := by
  have l (a : J) (z : ev x a=1) : 2*t ≤ ∑ v, visor x 2 v a := by
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    have f (i : I) (hi : i ∈ bank x a u) : 2*shut x a u i ≤ visor x 2 i a := by
      unfold shut;split
      · rename_i h;rw [mul_one];rcases matchCases x i with ⟨y,_⟩|e
        · exact visorSolo g hu m hi h y 2
        rcases farKind g e with l|l
        · exact visorShort g l hi h 2
        exact visorLong g l (blockedPair g e hi h).2 2
      rw [mul_zero];exact visorNN x (by decide) i a
    have y := (sum_le_sum f).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => visorNN x (by decide) v a))
    rw [← mul_sum] at y;have := darkLower g hu m p;omega
  have := visorLit g 2 t (by decide) l;omega
lemma litSingle (g : Good x) (d : ∀ a u, (u=1 ∨ u= -1) → (bank x a u).card=28 → ¬lightBank x a u) :
    2*parityCount x ≤ 2*(Lit x+5*(∑ v, zen x v))+3*N x 22 := by
  have l (a : J) (z : ev x a=1) : 2*1 ≤ ∑ v, visor x 1 v a := by
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    exact visorDark g hu m (d a u hu m)
  have := visorLit g 1 1 (by decide) l;omega

end A25.EvenCase
