import LeapsInBounds.Proofs.A25.GlassLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma litLow (g : Good x) (u : Loose x≤3) : Lit x ≤ Loose x+(∑ i, residualD x i) := by
  unfold Lit Loose;rw [← sum_add_distrib];apply sum_le_sum;intro i hi
  have l : loose x i ≤ Loose x := single_le_sum (f:=loose x) (fun j _ => looseNN g j) hi
  by_cases y : mate x i=i ∧ tollRay x ≤ deficit x i
  · simp only [ray,ite_eq_left y,loose,ite_eq_left y.1,sub_add_cancel]
    have e := (blindUpper g i);dsimp only at e
    rw [loose,ite_eq_left y.1] at l
    change blindMass x i ≤ deficit x i;omega
  simp only [ray,ite_eq_right y,mul_zero,sum_const_zero];exact add_nonneg (looseNN g i) (residualNN x i)

end A25.EvenCase
