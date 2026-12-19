import LeapsInBounds.Proofs.A25.Cone4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma coneJoin (g : Good x) (i j : I) :
    cusp x i+cusp x j+2*gap x i j*((∑ v, gap x i v^2)+(∑ v, gap x j v^2)-gap x i j^2) ≤
    cone x (fun v => gap x i v+gap x j v) := by
  let F (a b : I) := gap x i a*gap x a b*gap x j b
  have l (a b : I) : (if a=j then gap x i j*gap x j b^2 else 0)+
      (if b=i then gap x i j*gap x i a^2 else 0)-(if a=j then (if b=i then gap x i j^3 else 0) else 0) ≤ F a b := by
    unfold F;by_cases u : a=j
    · subst a;by_cases z : b=i
      · subst b;simp only [ite_true,gapRev x j i];exact le_of_eq (by ring)
      simp only [ite_true,ite_eq_right z];exact le_of_eq (by ring)
    by_cases z : b=i
    · subst b;simp only [ite_true,ite_eq_right u,gapRev x j i,gapRev x a i];exact le_of_eq (by ring)
    simp only [ite_eq_right z,ite_eq_right u,add_zero,sub_zero]
    exact mul_nonneg (mul_nonneg (gapNN g _ _) (gapNN g _ _)) (gapNN g _ _)
  have t := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => l a b))
  have flip (G : I → I → ℤ) : (∑ a, ∑ b, if a=j then G a b else 0) = ∑ b, G j b := by rw [sum_comm];simp
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,flip,← mul_sum] at t
  have k (a b : I) : (gap x i a+gap x j a)*gap x a b*(gap x i b+gap x j b) =
      gap x i a*gap x a b*gap x i b + gap x j a*gap x a b*gap x j b + F a b+F b a := by
    unfold F;rw [gapRev x b a];ring
  have u : (∑ a, ∑ b, F b a) = ∑ a, ∑ b, F a b := sum_comm
  unfold cusp cone;simp only [k,sum_add_distrib,u];linarith only [t]

end A25.EvenCase
