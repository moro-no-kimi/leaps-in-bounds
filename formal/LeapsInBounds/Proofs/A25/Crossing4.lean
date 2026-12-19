import LeapsInBounds.Proofs.A25.Bright4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v : Fin m} {a : J}

lemma brightIdentity (x : Code m) (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16)
    (b : X x j a = X x i a) (c : X x k a = X x i a) (hu : u ∈ tips x i j k) :
    (∑ v, E x 18 u v * matchSign x i a v) = 1 + ∑ v ∈ bright x i j k a, E x 18 u v := by
  have ij : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  have ik : i ≠ k := by rintro rfl; rw [Dself] at f; omega
  have jk : j ≠ k := by rintro rfl; rw [Dself] at h; omega
  have eq (v : Fin m) : E x 18 u v * matchSign x i a v = (if v=i then E x 18 u i else 0)+
      (if v=j then E x 18 u j else 0)+(if v=k then E x 18 u k else 0)+
      if v ≠ i ∧ v ≠ j ∧ v ≠ k ∧ X x v a = X x i a then E x 18 u v else 0 := by
    by_cases d : v=i
    · subst v; simp [matchSign,ij,ik]
    by_cases z : v=j
    · subst v; simp [matchSign,d,b,jk]
    by_cases y : v=k
    · subst v; simp [matchSign,d,z,c]
    simp [matchSign,d,z,y]
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,tipCenter x e f h hu,bright,sum_filter]
lemma crossingLower (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (r : deg x 18 k = 5)
    (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16)
    (b : X x j a = X x i a) (c : X x k a = X x i a) :
    24 ≤ (∑ v ∈ bright x i j k a, ∑ u ∈ tips x i j k, E x 18 u v) + 2*(5*(m:ℤ)-N x 18) := by
  have l (u : Fin m) (hu : u ∈ tips x i j k) :
      1-X x i a*X x u a ≤ (∑ v ∈ bright x i j k a, E x 18 u v)+2*(5-deg x 18 u) := by
    have eq := brightIdentity x e f h b c hu
    have y := epos x (bright x i j k a) u 18
    simp_rw [Esymm x 18 _ u] at y
    have t := brightDeg g i a u (by omega); omega
  have y := sum_le_sum l
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun u => 5-deg x 18 u) (subset_univ (tips x i j k))
    (fun u _ _ => sub_nonneg.mpr (cap18 g u))
  rw [sum_sub_distrib (s:=univ),sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at z
  have l1 := fourOpposite g p e f h b c
  have l2 := fourOpposite g q (by rw [Dsymm,e] : D x j i=16) h f b.symm (c.trans b.symm)
  have l3 := fourOpposite g r (by rw [Dsymm,f] : D x k i=16) (by rw [Dsymm,h] : D x k j=16) e c.symm (b.trans c.symm)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,tipSum x e f h,tipSum x e f h (fun u => X x u a),
    sum_comm (s:=tips x i j k) (t:=bright x i j k a)] at y
  simp only [sum_const,nsmul_eq_mul,shell_card,p,q,r] at y
  unfold Y vec at l1 l2 l3; rw [b] at l2; rw [c] at l3; rw [l1,l2,l3] at y
  unfold N; nlinarith only [Xsq x i a,y,z]
lemma crossingBudget (x : Code m) (S : Finset (Fin m)) : 2*(∑ v ∈ Sᶜ, ∑ u ∈ S, E x 14 u v) ≤ N x 14 := by
  have y : (∑ v ∈ Sᶜ, ∑ u ∈ S, E x 14 u v) = ∑ u ∈ S, ∑ v ∈ Sᶜ, E x 14 v u := by
    rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _; rw [Esymm]
  have l (U : Finset (Fin m)) (v : Fin m) : ∑ u ∈ U, E x 14 u v ≤ deg x 14 v := by
    simp_rw [Esymm x 14 _ v]; exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun u _ _ => by unfold E; split <;> decide)
  have z := sum_le_sum (s:=Sᶜ) (fun v _ => l S v)
  have t := sum_le_sum (s:=S) (fun v _ => l Sᶜ v)
  have := sum_add_sum_compl S (deg x 14); unfold N; omega

end A25.EvenCase
