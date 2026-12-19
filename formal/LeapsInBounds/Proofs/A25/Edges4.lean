import LeapsInBounds.Proofs.A25.TightTrace4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def heavy (x : Code 54) (i j : I) := 2*E x 16 i j+3*E x 18 i j
lemma eNonneg (x : Code 54) (n : ℤ) (i j : I) : 0 ≤ E x n i j := by unfold E; split <;> decide
lemma regularLengths (g : Good x) (d : N x 18 = 270) (i j : I) :
    i=j ∨ D x i j=12 ∨ D x i j=14 ∨ D x i j=16 ∨ D x i j=18 := by
  by_cases n : i=j
  · exact .inl n
  have a := regular54 g d i; have b := regular54 g d j
  have u := edge20 g (i:=i) (j:=j); have t := farIso g (i:=i) (j:=j); have := lengths g i j n
  by_contra! bad
  have := (t (by omega)).2.1 (by omega); omega
lemma gapHeavy (g : Good x) (d : N x 18 = 270) : gap x = fun i j => heavy x i j + 1*E x 14 i j := by
  funext i j; unfold gap heavy E
  rcases regularLengths g d i j with h|h|h|h|h
  · subst j; norm_num [Dself]
  all_goals have ne : i ≠ j := by rintro rfl; rw [Dself] at h; omega
  all_goals simp [h,ne]
lemma noMixed (g : Good x) (d : N x 18 = 270) (e : D x i j = 18) (f : D x i k = 16 ∨ D x i k = 18)
    (n : j ≠ k) : D x j k = 12 := by
  rcases f with f|f
  · exact (oneCross g e (regular54 g d i).1 (regular54 g d j).1 f).1
  exact starClean g i (regular54 g d i).1 j k e f n
lemma heavyZero (g : Good x) (d : N x 18 = 270) : cyc (heavy x) (heavy x) (heavy x) = 0 := by
  apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _; apply sum_eq_zero; intro k _
  have z (u v : I) (ne : heavy x u v ≠ 0) : D x u v = 16 ∨ D x u v = 18 := by
    unfold heavy E at ne; split_ifs at ne <;> omega
  by_contra t
  obtain ⟨w,c⟩ := mul_ne_zero_iff.mp t; obtain ⟨a,b⟩ := mul_ne_zero_iff.mp w
  have u := z i j a; have v := z j k b; have l := z k i c
  have ij : i ≠ j := by rintro rfl; rw [Dself] at u; omega
  have jk : j ≠ k := by rintro rfl; rw [Dself] at v; omega
  have ki : k ≠ i := by rintro rfl; rw [Dself] at l; omega
  have u' := u; have v' := v; have l' := l
  rw [Dsymm x i j] at u'; rw [Dsymm x j k] at v'; rw [Dsymm x k i] at l'
  have t1 : D x i j ≠ 18 := fun y => by have := noMixed g d y l' jk; omega
  have t2 : D x j k ≠ 18 := fun y => by have := noMixed g d y u' ki; omega
  have t3 : D x k i ≠ 18 := fun y => by have := noMixed g d y v' ij; omega
  exact regularNoTri g d i j k (by omega) (by rw [Dsymm]; omega) (by omega)
lemma heavyTwo (g : Good x) (d : N x 18 = 270) :
    cyc (E x 14) (heavy x) (heavy x) = 4*cyc (E x 14) (E x 16) (E x 16) := by
  simp only [cyc,mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _
  by_cases h : D x i j = 14
  · have n : i ≠ j := by rintro rfl; rw [Dself] at h; omega
    have y := noMixed g d (i:=k) (j:=i) (k:=j)
    have z := noMixed g d (i:=k) (j:=j) (k:=i)
    rw [Dsymm x j i] at z; simp only [heavy,E,h,ite_true,Dsymm x j k]
    by_cases a : D x k i=18
    · have m : ¬(D x k j=16 ∨ D x k j=18) := fun v => by have := y a v n; omega
      simp [a,show D x k j ≠ 16 by omega,show D x k j ≠ 18 by omega]
    by_cases b : D x k j=18
    · have m : ¬(D x k i=16 ∨ D x k i=18) := fun v => by have := z b v n.symm; omega
      simp [b,show D x k i ≠ 16 by omega,a]
    simp only [ite_eq_right a,ite_eq_right b]; ring
  simp [E,h]

end A25.EvenCase