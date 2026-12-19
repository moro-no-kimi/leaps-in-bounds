import LeapsInBounds.Proofs.A25.Core4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i : Fin m}

lemma mixed (g : Good x) (h : deg x 18 i = 5) {T : Finset (Fin m)} (sub : T ⊆ shell x i 16)
    (b c : ℤ) (bc : (b=5 ∧ c=2 ∧ (T.card:ℤ)=4) ∨ (b=3 ∧ c=1 ∧ (T.card:ℤ)=3)) :
    (T.card:ℤ)=3 ∧ ∑ a, Y x i a * vec x T a = 15 := by
  let U := shell x i 18
  have n : (U.card:ℤ) = 5 := (shell_card x i 18).trans h
  have dis : Disjoint U T := by
    apply disjoint_left.mpr; intro j hj hj'; have := (mem_filter.mp hj).2; have := (mem_filter.mp (sub hj')).2; omega
  have q (a : J) : 1 ≤ b^2 + c^2*vec x U a^2 + vec x T a^2 +
      2*b*c*(X x i a*vec x U a) + 2*b*(X x i a*vec x T a) + 2*c*(vec x U a*vec x T a) := by
    have f : 1 ≤ (b*X x i a + c*vec x U a + vec x T a)^2 := by
      apply sq_ge_one_of_odd; have := vecParity x U a; have := vecParity x T a
      rcases bc with ⟨rfl,rfl,w⟩|⟨rfl,rfl,w⟩ <;> rcases Xpm x i a with z|z <;> rw [z] <;> omega
    rw [add_sq,add_sq,mul_pow,Xsq] at f; nlinarith only [f]
  have p (j : Fin m) (hj : j ∈ U) : dot x i j = -11 := by rw [dot_dist,(mem_filter.mp hj).2]; decide
  have r (j : Fin m) (hj : j ∈ T) : dot x i j = -7 := by rw [dot_dist,(mem_filter.mp (sub hj)).2]; decide
  have f := sum_le_sum (s:=univ) (fun a _ => q a)
  simp only [sum_add_distrib,← mul_sum,rowVec,sum_congr rfl p,sum_congr rfl r,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_ofNat,n] at f
  have u := vecBound g U; have v := vecBound g T; have w := crossBound g U T dis
  rw [n] at u w
  change (T.card:ℤ)=3 ∧ ∑ a, vec x U a * vec x T a = 15
  rcases bc with ⟨rfl,rfl,y⟩|⟨rfl,rfl,y⟩ <;> rw [y] at f v w ⊢ <;> omega

theorem cap16 (g : Good x) (h : deg x 18 i = 5) : deg x 16 i ≤ 3 := by
  by_contra bad
  obtain ⟨T,sub,n⟩ := exists_subset_card_eq (show 4 ≤ (shell x i 16).card by have := shell_card x i 16; omega)
  have := (mixed g h sub 5 2 (by left; omega)).1; omega

theorem fullCross (g : Good x) (h : deg x 18 i = 5) (c : deg x 16 i = 3) {j k : Fin m}
    (e : D x i j = 18) (f : D x i k = 16) : D x j k = 12 := by
  let U := shell x i 18
  let T := shell x i 16
  have n : (U.card:ℤ) = 5 := (shell_card x i 18).trans h
  have t : (T.card:ℤ) = 3 := (shell_card x i 16).trans c
  have eq := (mixed g h (Subset.refl T) 3 1 (by right; omega)).2
  unfold Y at eq; rw [crossVec] at eq
  by_contra bad
  have a : j ∈ U := by simp [U,shell,e]
  have b : k ∈ T := by simp [T,shell,f]
  have r (u : Fin m) (hu : u ∈ U) (v : Fin m) (hv : v ∈ T) :
      dot x u v ≤ 1 - if u=j then (if v=k then 1 else 0) else 0 := by
    have ne : u ≠ v := by have := (mem_filter.mp hu).2; have := (mem_filter.mp hv).2; rintro rfl; omega
    have l := dotMax g ne
    by_cases p : u=j ∧ v=k
    · obtain ⟨rfl,rfl⟩ := p; rw [dot_dist] at l ⊢; simp; omega
    split_ifs <;> omega
  have v (u : Fin m) (hu : u ∈ U) : ∑ z ∈ T, dot x u z ≤ 3 - (if u=j then 1 else 0) := by
    apply (sum_le_sum (r u hu)).trans; by_cases p : u=j <;> simp [p,sum_sub_distrib,t,b]
  have l := sum_le_sum v
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,n,sum_ite_eq',ite_eq_left a] at l
  change ∑ u ∈ U, ∑ v ∈ T, dot x u v = 15 at eq; omega

/-- Every forbidden 54-row configuration contains the indicated saturated pair. -/
theorem forcedPair (bad : ¬ UpperBound 25 12 53) :
    ∃ y : Code 54, Good y ∧ 164 ≤ N y 18 ∧ N y 18 ≤ 270 ∧
      21 ≤ (∑ u, ∑ v, choiceEdge y u v) ∧
      ∃ i j, D y i j = 18 ∧ deg y 18 i = 5 ∧ deg y 18 j = 5 ∧
      deg y 14 i + deg y 14 j ≤ 1 ∧ deg y 16 i ≤ 3 ∧ deg y 16 j ≤ 3 ∧
      (∀ v, D y i v < 20) ∧ (∀ v, D y j v < 20) := by
  obtain ⟨y,g,l,u,c⟩ := reduction53 bad
  refine ⟨y,g,l,u,c,?_⟩
  by_contra no
  have z (i j : I) : choiceEdge y i j = 0 := by
    unfold choiceEdge; split
    · rename_i a; obtain ⟨e,di,dj,b,p,q⟩ := a
      exact False.elim (no ⟨i,j,e,di,dj,b,cap16 g di,cap16 g dj,p,q⟩)
    · rfl
  simp [z] at c
end A25.EvenCase
