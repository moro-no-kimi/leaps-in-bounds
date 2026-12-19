import LeapsInBounds.Proofs.A25.Tilted4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma row22 (g : Good x) (e : D x i j = 22) (r : ℤ) (hr : r=16 ∨ r=18) :
    (∑ z ∈ both x i j r, dot x i z) ≤ ((both x i j r).card:ℤ) -(2*r-24)*deg x r i := by
  have h (z : I) (hz : z ∈ both x i j r) : dot x i z ≤ 1-(2*r-24)*(if z ∈ shell x i r then 1 else 0) := by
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

lemma sixAt22 (g : Good x) (e : D x i j=22) (c : deg x 16 i+deg x 16 j=12) : deg x 16 i ≤ 6 := by
  let T := both x i j 16
  have a : (T.card:ℤ)=12 := (cardBoth x i j (by omega) _ (by decide)).trans c
  have y := Uvec g (show 20 ≤ D x i j by omega) (r:=16) (by decide) (Subset.refl T)
  have b := vecBound g T; rw [a] at y b
  let L (z : J) := 6*U x i j z+vec x T z
  have w (z : J) : L z^2=36*U x i j z^2+12*(U x i j z*vec x T z)+vec x T z^2 := by unfold L;ring
  have norm : (∑ z, L z^2) ≤ 0 := by
    simp only [w,sum_add_distrib,← mul_sum,U2,e];linarith only [y,b]
  have van (z : J) : L z=0 := by
    have h := single_le_sum (s:=univ) (f:=fun v => L v^2) (fun v _ => sq_nonneg _) (mem_univ z)
    nlinarith only [norm,h]
  have h : ∑ z, X x i z*L z=0 := by simp [van]
  have u : ∑ z, X x i z * U x i j z = 6 := by
    simp only [U,mul_add,sum_add_distrib]; change dot x i i + dot x i j = _; rw [dot_dist,dot_dist,Dself,e]; decide
  simp only [L,mul_add,mul_left_comm (X x i _) (6:ℤ),sum_add_distrib,← mul_sum,u,rowVec] at h
  have p := row22 g e 16 (.inl rfl);unfold T at a h;omega
lemma three20 (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=3) :
    deg x 16 i+deg x 16 j ≤ 13 := by
  by_contra! bad
  obtain ⟨T,s,u⟩ := pickBoth e.ge 16 (by decide) 14 (by omega)
  have y := jointSOS g e.ge (Subset.refl (both x i j 18)) s 7 (by decide)
  rw [e,cardBoth x i j e.ge 18 (by decide),d,u] at y;norm_num at y

end A25.EvenCase
