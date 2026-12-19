import LeapsInBounds.Proofs.A25.Even4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 3000000
variable {x : Code 54}

def choiceEdge (x : Code 54) (i j : I) : ℤ :=
  if D x i j = 18 ∧ deg x 18 i = 5 ∧ deg x 18 j = 5 ∧ deg x 14 i + deg x 14 j ≤ 1 ∧
    (∀ v, D x i v < 20) ∧ (∀ v, D x j v < 20) then 1 else 0
lemma tightWeight (x : Code 54) (i : I) : deg x 18 i * tight x i = 5*tight x i := by
  unfold tight; split_ifs <;> omega
lemma edgeWeight (x : Code 54) (i j : I) :
    E x 18 i j * (tight x i+tight x j-2) ≤ 2*choiceEdge x i j := by
  have z (a : I) : mate x a = a → ∀ v, D x a v < 20 := by
    intro h; rcases matchCases x a with t|t
    · exact t.2
    rw [h,Dself] at t; omega
  have := deg_nn x 14 i; have := deg_nn x 14 j
  unfold E choiceEdge; split
  · rename_i e; rw [one_mul]
    by_cases u : mate x i = i ∧ mate x j = j
    · have p := z i u.1; have q := z j u.2
      unfold tight; split_ifs <;> first | omega | (rename_i hh; exact False.elim (hh ⟨e, by omega, by omega, by omega, p, q⟩))
    unfold tight; split_ifs <;> omega
  · rw [zero_mul]; split <;> omega
lemma doubleSum (x : Code 54) :
    (∑ i, ∑ j, E x 18 i j * (tight x i + tight x j - 2)) =
      10*(∑ i, tight x i) - 2*N x 18 := by
  have e : (∑ i, ∑ j, E x 18 i j * tight x j) = ∑ i, deg x 18 i * tight x i := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; unfold deg; rw [sum_mul]
    apply sum_congr rfl; intro j _; rw [Esymm]
  simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,e,← sum_mul]
  unfold deg at *; unfold N deg; simp_rw [show ∀ i, (∑ j, E x 18 i j)*tight x i = 5*tight x i from tightWeight x]
  rw [← mul_sum]; ring

theorem manyEdges (g : Good x) : 21 ≤ ∑ i, ∑ j, choiceEdge x i j := by
  have v := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => edgeWeight x i j))
  rw [doubleSum] at v; simp only [← mul_sum] at v
  have l := (saturatedLoad g).1
  simp only [load,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  unfold N at v; unfold I at *; omega

lemma starClean {m : ℕ} {y : Code m} (g : Good y) (i : Fin m) (hi : deg y 18 i = 5)
    (j k : Fin m) (e : D y i j = 18) (f : D y i k = 18) (ne : j ≠ k) : D y j k = 12 := by
  let T := shell y i 18
  have n : (T.card:ℤ) = 5 := (shell_card y i 18).trans hi
  have mj : j ∈ T := by simp [T,shell,e]
  have mk : k ∈ T := by simp [T,shell,f]
  have u := (starSOS g i T (Subset.refl _) 2 (by omega)).1
  have l : 145 ≤ ∑ a, vec y T a ^ 2 := by
    have v (a : J) : (2*X y i a + vec y T a)^2 = 4 + 4*(X y i a*vec y T a)+vec y T a ^ 2 := by
      rw [add_sq,mul_pow,Xsq]; ring
    have p : ∑ z ∈ T, dot y i z = (T.card:ℤ)*(-11) := by
      have r (z : Fin m) (hz : z ∈ T) : dot y i z = -11 := by rw [dot_dist,(mem_filter.mp hz).2]; decide
      rw [sum_congr rfl r]; simp
    simp only [v,sum_add_distrib,← mul_sum,rowVec,p,n,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u; omega
  by_contra bad
  have w (v : Fin m) (hv : v ∈ T) (z : Fin m) (_hz : z ∈ T) :
      dot y v z ≤ 1 + (if z=v then 24 else 0) - (if v=j then (if z=k then 1 else 0) else 0) := by
    by_cases q : v=z
    · subst z; rw [dot_dist,Dself]; split_ifs <;> omega
    have a := dotMax g q
    by_cases t : v=j ∧ z=k
    · obtain ⟨rfl,rfl⟩ := t; rw [dot_dist] at a ⊢; split_ifs <;> omega
    split_ifs <;> omega
  have ub (v : Fin m) (hv : v ∈ T) : ∑ z ∈ T, dot y v z ≤ 29 - (if v=j then 1 else 0) := by
    apply (sum_le_sum (w v hv)).trans
    by_cases t : v=j <;> simp [t,sum_sub_distrib,sum_add_distrib,hv,mj,mk,n]
  have b := sum_le_sum ub
  simp only [sq,crossVec] at l
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,n,sum_ite_eq',ite_eq_left mj] at b; omega

theorem reduction53 (bad : ¬ UpperBound 25 12 53) :
    ∃ x : Code 54, Good x ∧ 164 ≤ N x 18 ∧ N x 18 ≤ 270 ∧ 21 ≤ ∑ i, ∑ j, choiceEdge x i j := by
  obtain ⟨y,g⟩ := normalize54 bad
  have h := sum_le_sum (s:=univ) (fun i _ => cap18 g i)
  exact ⟨y,g,(saturatedLoad g).2,by simpa [N] using h,manyEdges g⟩
end A25.EvenCase