import LeapsInBounds.Proofs.A25.LowRow4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

def leaf (x : Code 54) (i : I) : ℤ := if deg x 18 i ≤ 1 then 1 else 0
def leaves (x : Code 54) (C : Finset I) := ∑ i ∈ C, leaf x i
def leafBank (x : Code 54) (a : J) (u : ℤ) :=
  ∀ i ∈ bank x a u, 2 ≤ deg x 18 i → ∃ j ∉ bank x a u, 18 ≤ D x i j
lemma leafNN (x : Code 54) (i : I) : 0 ≤ leaf x i := by unfold leaf;split <;> decide
lemma leavesMono (x : Code 54) (s : C ⊆ F) : leaves x C ≤ leaves x F :=
  sum_le_sum_of_subset_of_nonneg s fun _ _ _ => leafNN _ _
lemma leavesNN (x : Code 54) (C : Finset I) : 0 ≤ leaves x C := sum_nonneg fun _ _ => leafNN _ _
lemma leafCap (g : Good x) (i : I) : 4*leaf x i ≤ deficit x i := by
  have := cap18 g i;unfold leaf deficit;split <;> omega
lemma leafCount (g : Good x) (short : ∀ i j, D x i j<20) :
    1 ≤ leaves x univ ∧ 4*leaves x univ ≤ 270-N x 18 ∧ leaves x univ ≤ 2 := by
  obtain ⟨i,h⟩ := lowRow g short
  have t := single_le_sum (s:=univ) (f:=leaf x) (fun _ _ => leafNN _ _) (mem_univ i)
  rw [show leaf x i=1 by simp [leaf,h]] at t
  have y := sum_le_sum (s:=univ) fun i _ => leafCap g i;rw [← mul_sum,deficitSum4] at y
  have z : 0 ≤ N x 14 := sum_nonneg fun _ _ => deg_nn _ _ _
  have := sumShort short;have := (scoreFloor g).1;unfold leaves;omega

def shade (x : Code 54) (i : I) (a : J) : ℤ := if 2 ≤ deg x 18 i then blind x i a else 0
lemma shadeNN (x : Code 54) (i : I) (a : J) : 0 ≤ shade x i a := by unfold shade;split;exact blindNN _ _ _;exact le_refl _
lemma shadeBudget (g : Good x) (i : I) : (∑ a, shade x i a)+4*leaf x i ≤ deficit x i := by
  by_cases d : 2 ≤ deg x 18 i
  · simpa [shade,d,leaf,show ¬deg x 18 i ≤ 1 by omega] using blindCount g d
  simpa [shade,d] using leafCap g i

lemma chooseLeaf (g : Good x) (short : ∀ i j, D x i j<20) :
    ∃ a u, (u=1 ∨ u= -1) ∧ (bank x a u).card=28 ∧ leafBank x a u := by
  by_contra! bad
  have f (a : J) (_ : a ∈ univ) : 32*ev x a ≤ 32*(∑ i, shade x i a)+(s x a^2-4*ev x a) := by
    have t := sum_nonneg (s:=univ) fun i _ => shadeNN x i a
    have z := a_small54 x a
    rcases classVal x a with e|e
    · omega
    by_cases v : s x a ≤ -6 ∨ 6 ≤ s x a
    · rcases v with l|l <;> nlinarith only [l,t,e]
    have m : s x a=2 ∨ s x a= -2 := by unfold ev at e;rw [s_eq] at *;omega
    obtain ⟨u,hu,k⟩ := oddSite x a e
    have sz : (bank x a u).card=28 := by have := bankSize x a hu;rcases hu with rfl|rfl <;> omega
    have q := bad a u hu sz;unfold leafBank at q;push Not at q
    obtain ⟨i,hi,d,r⟩ := q
    have y := single_le_sum (s:=univ) (f:=fun i => shade x i a) (fun i _ => shadeNN x i a) (mem_univ i)
    rw [shade,ite_eq_left d,blindTip hi r] at y;omega
  have h := sum_le_sum f;rw [← mul_sum,sum_add_distrib,← mul_sum,sum_comm,sum_sub_distrib,← mul_sum] at h
  have y := sum_le_sum (s:=univ) fun i _ => shadeBudget g i;rw [sum_add_distrib,← mul_sum,deficitSum4] at y
  have z : 0 ≤ N x 14 := sum_nonneg fun _ _ => deg_nn _ _ _
  have v := dimGrid g short;have := sq_nonneg (parityCount x-8);have := (leafCount g short).1
  have := (parityGrid g).1;unfold leaves parityCount A at *;omega

end A25.EvenCase
