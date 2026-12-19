import LeapsInBounds.Proofs.A25.Windowless4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j : Fin m}

lemma bothRow (g : Good x) (e : D x i j = 20) (r : ℤ) (hr : r=16 ∨ r=18) :
    (∑ z ∈ both x i j r, dot x i z) ≤ ((both x i j r).card:ℤ) -(2*r-24)*deg x r i := by
  have h (z : Fin m) (hz : z ∈ both x i j r) : dot x i z ≤ 1-(2*r-24)*(if z ∈ shell x i r then 1 else 0) := by
    split
    · rename_i t; rw [dot_dist,(mem_filter.mp t).2]; linarith
    have a := inBoth.mp hz
    have ne : i ≠ z := by rintro rfl; rw [Dself,Dsymm x j i] at a; omega
    simpa using dotMax g ne
  have u := sum_le_sum h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_boole] at u
  have s : (both x i j r).filter (fun z => z ∈ shell x i r) = shell x i r := by
    ext z; simp [both]
  rw [s,shell_card] at u; simpa using u
lemma farSide (g : Good x) (e : D x i j = 20) (d : deg x 18 i + deg x 18 j = 5)
    (c : deg x 16 i + deg x 16 j = 4) : 3*deg x 18 i + deg x 16 i ≤ 9 := by
  let S := both x i j 18; let T := both x i j 16
  have a : (S.card:ℤ)=5 := (cardBoth x i j e.ge _ (by decide)).trans d
  have b : (T.card:ℤ)=4 := (cardBoth x i j e.ge _ (by decide)).trans c
  have dis : Disjoint S T := by
    apply disjoint_left.mpr; intro v hv hv'
    have := inBoth.mp hv; have := inBoth.mp hv'; have := perimeter x i j v; omega
  let L (z : J) := 6*U x i j z + 2*vec x S z + vec x T z
  have id (z : J) : L z ^ 2 = 36*U x i j z ^ 2 + 4*vec x S z ^ 2 + vec x T z ^ 2 +
      24*(U x i j z * vec x S z) + 12*(U x i j z * vec x T z) + 4*(vec x S z * vec x T z) := by unfold L; ring
  have us := Uvec g e.ge (r:=18) (by decide) (Subset.refl S)
  have ut := Uvec g e.ge (r:=16) (by decide) (Subset.refl T)
  have bs := vecBound g S; have bt := vecBound g T; have st := crossBound g _ _ dis
  rw [a] at us bs st; rw [b] at ut bt st
  have norm : ∑ z, L z ^ 2 ≤ 4 := by
    simp only [id,sum_add_distrib,← mul_sum,U2,e]; linarith only [us,ut,bs,bt,st]
  have low (z : J) : 0 ≤ 2*(X x i z * L z)+L z ^ 2 := by
    have u : 1 ≤ (X x i z+L z)^2 := by
      apply sq_ge_one_of_odd; have := vecParity x T z; unfold L; have := Xpm x i z; omega
    rw [add_sq,Xsq] at u; linarith
  have l := sum_nonneg (s:=univ) (fun z _ => low z)
  rw [sum_add_distrib,← mul_sum] at l
  have p := bothRow g e 18 (.inr rfl); have q := bothRow g e 16 (.inl rfl)
  have u : ∑ z, X x i z * U x i j z = 10 := by
    simp only [U,mul_add,sum_add_distrib]; change dot x i i + dot x i j = _; rw [dot_dist,dot_dist,Dself,e]; decide
  have h : (∑ z, X x i z*L z) = 6*10+2*(∑ v ∈ S, dot x i v)+∑ v ∈ T, dot x i v := by
    simp only [L,mul_add,mul_left_comm (X x i _) (6:ℤ),mul_left_comm (X x i _) (2:ℤ),sum_add_distrib,← mul_sum,u,rowVec]
  simp only [S,T] at a b h; rw [a] at p; rw [b] at q; linarith only [p,q,h,l,norm]

theorem sharp20 (g : Good x) (e : D x i j = 20) (d : deg x 18 i + deg x 18 j = 5) :
    deg x 16 i + deg x 16 j ≤ 3 := by
  by_contra! u; have l := edge20 g e
  have c : deg x 16 i + deg x 16 j = 4 := by omega
  have t := farSide g e d c
  have := farSide g (i:=j) (j:=i) (by rw [Dsymm,e]) (by omega) (by omega); omega
end A25.EvenCase