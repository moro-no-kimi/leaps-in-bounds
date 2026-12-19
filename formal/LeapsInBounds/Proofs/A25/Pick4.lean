import LeapsInBounds.Proofs.A25.Focus4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def middle (x : Code 54) (i : I) := ∑ j ∈ shell x i 16, ∑ k ∈ shell x i 16, E x 14 j k
lemma countMiddle (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) :
    ∑ i, middle x i ≤ N x 14 := by
  have y (i j : I) (h : D x i j=14) : (∑ u ∈ shell x i 16, E x 16 j u) ≤ 1 := by
    by_cases e : deg x 16 i=2
    · have z := touchBound g (regular54 g d i).1 h (c i)
      have p : 0 ≤ touch x i j 18 := sum_nonneg fun u _ => gapNN g j u
      have l : 2*(∑ u ∈ shell x i 16, E x 16 j u) ≤ touch x i j 16 := by
        rw [mul_sum]; apply sum_le_sum; intro u _
        unfold E; split
        · rename_i v; have n : j ≠ u := by rintro rfl; rw [Dself] at v; omega
          simp [gap,n,v]
        simpa using gapNN g j u
      omega
    have w := sum_le_sum (s:=shell x i 16) (fun u _ => show E x 16 j u ≤ 1 by unfold E; split <;> decide)
    rw [sum_const,nsmul_eq_mul,shell_card] at w; have := c i; omega
  have l : (∑ i, middle x i) = cyc (E x 16) (E x 14) (E x 16) := by
    unfold middle cyc shell; simp only [sum_filter]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [ite_sum_zero]; apply sum_congr rfl; intro k _; rw [Esymm x 16 k i]; unfold E; split_ifs <;> decide
  rw [l,rotate]; unfold cyc N deg; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  have z : (∑ k, E x 14 i j*E x 16 j k*E x 16 k i) = E x 14 i j*(∑ k ∈ shell x i 16, E x 16 j k) := by
    unfold shell; rw [sum_filter,mul_sum]; apply sum_congr rfl; intro k _; rw [Esymm x 16 k i]; unfold E;split_ifs <;> decide
  rw [z]; by_cases h : D x i j=14
  · simpa [E,h] using y i j h
  simp [E,h]

theorem pickCenter (g : Good x) (d : N x 18=270) (s : sparse x) :
    ∃ i j k, j ≠ k ∧ deg x 14 i=0 ∧ shell x i 16={j,k} ∧ D x j k=12 ∧
      ∀ a, ev x a=1 → |pulse x i a|<24 := by
  obtain ⟨a,k0,n,e,_,m⟩ := solePair g d s
  by_contra! bad
  have h (i : I) : 2 ≤ 2*deg x 14 i+2*(2-deg x 16 i)+middle x i+2*(∑ a, loud x a i) := by
    have l : 0 ≤ middle x i := sum_nonneg (fun j _ => sum_nonneg (fun k _ => eNonneg _ _ _ _))
    have u (a : J) (_ : a ∈ univ) : 0 ≤ loud x a i := by unfold loud; split <;> decide
    have w := sum_nonneg u; have := deg_nn x 14 i; have := s.1 i
    by_cases b : deg x 14 i=0 ∧ deg x 16 i=2
    · obtain ⟨j,k,q,f⟩ := card_eq_two.mp (show (shell x i 16).card=2 by have := shell_card x i 16; omega)
      have z : D x i j=16 := (mem_filter.mp (show j ∈ shell x i 16 by simp [f])).2
      have v : D x i k=16 := (mem_filter.mp (show k ∈ shell x i 16 by simp [f])).2
      have p : D x j k=12 ∨ D x j k=14 := by
        have r := regularLengths g d j k; have := regularNoTri g d i j k z v
        have t : D x j k≠18 := by
          intro y; have l := noMixed g d y (Or.inl (show D x j i=16 by rw [Dsymm,z])) (by rintro rfl; rw [Dself] at v;omega)
          rw [Dsymm] at l; omega
        rcases r with r|r|r|r|r
        · exact (q r).elim
        all_goals omega
      rcases p with p|p
      · obtain ⟨u0,t0,h0⟩ := bad i j k q b.1 f p
        have := single_le_sum u (mem_univ u0); have v0 : loud x u0 i=1 := by simp [loud,t0,h0]
        omega
      have : middle x i=2 := by simp [middle,f,q]; norm_num [E,Dself,p,Dsymm x k j]
      omega
    omega
  have t := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at t
  have := fewLoud g m a k0; have := countMiddle g d s.1; unfold N at *; unfold I at *; omega

end A25.EvenCase