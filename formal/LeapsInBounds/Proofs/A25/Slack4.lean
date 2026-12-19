import LeapsInBounds.Proofs.A25.Grid4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def mixB (x : Code 54) := ∑ i, deg x 14 i*(2-deg x 16 i)
def slack (x : Code 54) (m : ℤ) := ∑ i, ∑ j, E x 14 i j*((m-deg x 14 i)*(m-deg x 14 j))
lemma sumEnds (x : Code 54) (f : I → ℤ) : (∑ i, ∑ j, E x 14 i j*(f i+f j)) = 2*∑ i, deg x 14 i*f i := by
  have y : (∑ i, ∑ j, E x 14 i j*f j) = ∑ i, ∑ j, E x 14 i j*f i := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [Esymm]
  simp only [mul_add,sum_add_distrib,y,deg,sum_mul,two_mul]
lemma slackLower (x : Code 54) (m : ℤ) (h : 0 ≤ m) (c : ∀ i, deg x 16 i ≤ 2)
    (u : ∀ i, deg x 14 i ≤ m+2*(2-deg x 16 i)) : -4*m*mixB x ≤ slack x m := by
  have z (i j : I) : -2*m*(E x 14 i j*((2-deg x 16 i)+(2-deg x 16 j))) ≤
      E x 14 i j*((m-deg x 14 i)*(m-deg x 14 j)) := by
    rw [mul_left_comm (-2*m) (E x 14 i j)]
    apply mul_le_mul_of_nonneg_left _ (eNonneg _ _ _ _)
    have a := sub_nonneg.mpr (c i); have b := sub_nonneg.mpr (c j)
    rw [show (m-deg x 14 i)*(m-deg x 14 j) =
        (m+2*(2-deg x 16 i)-deg x 14 i)*(m-deg x 14 j)-2*(2-deg x 16 i)*(m-deg x 14 j) by ring]
    rcases le_total m (deg x 14 i) with y|y <;> rcases le_total m (deg x 14 j) with l|l
    · nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr y) (sub_nonpos.mpr l),mul_nonneg h (add_nonneg a b)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (u i)) (sub_nonneg.mpr l),mul_nonneg a (deg_nn x 14 j),mul_nonneg h b]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (u j)) (sub_nonneg.mpr y),mul_nonneg b (deg_nn x 14 i),mul_nonneg h a]
    nlinarith only [mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr l),mul_nonneg h (add_nonneg a b)]
  have w := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => z i j))
  simp only [← mul_sum] at w
  rw [sumEnds x (fun i => 2-deg x 16 i)] at w
  unfold slack mixB; linarith only [w]
lemma slackProjection (g : Good x) (d : N x 18=270) (m : ℤ) :
    4*slack x m + (24+8*m)*bSquare x ≤ 36*A x + (24+4*m^2)*N x 14 + N x 14^2+96*mixB x := by
  let F := fun i => deg x 14 i
  have h (i j : I) : F i*F j*dot x i j+4*(E x 14 i j*((m-F i)*(m-F j)))+4*m*(E x 14 i j*(F i+F j)) ≤
      F i*F j + (if i=j then 24*F i ^ 2 else 0)+4*m^2*E x 14 i j := by
    by_cases y : i=j
    · subst j; norm_num [dot_dist,Dself,E]; nlinarith
    rw [ite_eq_right y]; unfold E; split
    · rename_i l; rw [dot_dist,l]; nlinarith
    have t := mul_le_mul_of_nonneg_left (dotMax g y) (mul_nonneg (deg_nn x 14 i) (deg_nn x 14 j))
    unfold F; linarith only [t]
  have t := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  have z : (∑ i, F i*H x i) = 2*N x 14 - 4*bSquare x + 8*mixB x := by
    have y (i : I) : F i*H x i = 2*F i-4*F i^2+8*(F i*(2-deg x 16 i)) := by rw [(regular54 g d i).2.2.2]; unfold F;ring
    simp only [y,sum_add_distrib,sum_sub_distrib,← mul_sum,F,N,bSquare,mixB]
  have w := weightL x F 6; rw [z] at w
  have e := sumEnds x F; change (∑ i, ∑ j, E x 14 i j*(F i+F j)) = 2*∑ i, F i*F i at e
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum] at t
  rw [e,← sum_mul] at t
  unfold slack bSquare mixB N at *; simp only [F,← sq] at *; unfold deg at *; nlinarith only [w,t]

end A25.EvenCase