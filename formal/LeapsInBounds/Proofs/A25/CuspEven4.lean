import LeapsInBounds.Proofs.A25.ConeClean4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma cuspEven (x : Code 54) (i : I) : cusp x i % 2=0 := by
  let F (a b : I) := if a<b then gap x i a*gap x a b*gap x i b else 0
  have e (a b : I) : gap x i a*gap x a b*gap x i b=F a b+F b a := by
    unfold F
    rcases lt_trichotomy a b with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst b;simp [gap]
    rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,gapRev x b a];ring
  have u : cusp x i=2*(∑ a, ∑ b, F a b) := by
    unfold cusp cone;simp only [e,sum_add_distrib];rw [two_mul];congr 1;rw [sum_comm]
  omega

end A25.EvenCase
