import LeapsInBounds.Proofs.A25.LeafPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma blindLeaf (g : Good x) (d : deg x 18 i=1) : (∑ a, blind x i a) ≤ 7 := by
  have z := (shell_card x i 18).trans d
  have r (a : J) (_ : a ∈ univ) : 1+8*blind x i a ≤ (2*X x i a+vec x (shell x i 18) a)^2 := by
    unfold blind;split
    · rename_i v;change _ ≤ (2*X x i a+Y x i a)^2
      rw [v,d];rcases Xpm x i a with e|e <;> rw [e] <;> decide
    have y := vecParity x (shell x i 18) a
    rw [mul_zero,add_zero];apply sq_ge_one_of_odd;omega
  have lim := (sum_le_sum r).trans (starSOS g i _ (Subset.refl _) 2 (by omega)).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,z] at lim;norm_num at lim;omega

/-- Every normalized putative 54-row counterexample has a far edge. -/
theorem mustFar (g : Good x) : ∃ i j, 20 ≤ D x i j := by
  by_contra! short
  obtain ⟨a,u,hu,m,l⟩ := chooseLeaf g short
  obtain ⟨s,q⟩ := leafPack g short hu l m
  have t (i : I) (_ : i ∈ univ) : 4*(∑ a, blind x i a) ≤ 7*deficit x i := by
    have f := single_le_sum (s:=univ) (f:=deficit x) (fun j _ => defPos4 g j) (mem_univ i)
    rw [deficitSum4] at f
    by_cases d : 2 ≤ deg x 18 i
    · have := blindCount g d;have := defPos4 g i;omega
    have e : deg x 18 i=1 := by unfold deficit at f;omega
    have := blindLeaf g e;unfold deficit;omega
  have y := sum_le_sum t;rw [← mul_sum,← mul_sum,deficitSum4] at y
  have := blindAll g short;have := (topCuspGrid g (by omega)).1;omega

end A25.EvenCase
