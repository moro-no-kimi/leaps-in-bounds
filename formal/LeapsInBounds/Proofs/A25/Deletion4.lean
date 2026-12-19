import LeapsInBounds.Proofs.A25.Global4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54}

def induced (x : Code 54) (T : Finset I) (i : I) := ∑ j ∈ T, E x 14 i j
lemma subEdgeCharge (x : Code 54) (T : Finset I) (i j : I) (a : i ∈ T) (b : j ∈ T) (e : D x i j = 14) :
    2*(induced x T i + induced x T j) ≤ (∑ v ∈ T, induced x T v)+2 := by
  have ne : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  let U : Finset I := {i,j}
  have sub : U ⊆ T := by intro v hv; simp [U] at hv; rcases hv with rfl|rfl <;> assumption
  have l (v : I) (_ : v ∈ T \ U) : E x 14 i v + E x 14 j v ≤ induced x T v := by
    have y := sum_le_sum_of_subset_of_nonneg (f:=E x 14 v) sub
      (fun k _ _ => show 0 ≤ E x 14 v k by unfold E; split <;> decide)
    rw [Esymm x 14 i v,Esymm x 14 j v]; simpa [U,ne,induced] using y
  have h := sum_le_sum l
  have eq := sum_sdiff sub (f:=fun v => E x 14 i v + E x 14 j v)
  have eq' := sum_sdiff sub (f:=induced x T)
  have s : ∑ v ∈ U, (E x 14 i v + E x 14 j v) = 2 := by
    have r : D x j i = 14 := by rw [Dsymm,e]
    simp [U,ne,E,Dself,e,r]
  rw [s,sum_add_distrib (s:=T)] at eq
  have p : ∑ v ∈ U, induced x T v = induced x T i + induced x T j := by simp [U,ne]
  rw [p] at eq'; unfold induced at *; linarith only [h,eq,eq']
lemma subSquare (x : Code 54) (T : Finset I) :
    4*(∑ i ∈ T, induced x T i ^ 2) ≤ ((∑ i ∈ T, induced x T i)+2)*(∑ i ∈ T, induced x T i) := by
  have f (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) :
      2*(E x 14 i j * induced x T i + E x 14 i j * induced x T j) ≤ ((∑ v ∈ T, induced x T v)+2)*E x 14 i j := by
    unfold E; split
    · rename_i h; simpa using subEdgeCharge x T i j hi hj h
    simp
  have h := sum_le_sum (s:=T) (fun i hi => sum_le_sum (s:=T) (f i hi))
  have p (i : I) : ∑ j ∈ T, E x 14 i j * induced x T i = induced x T i ^ 2 := by rw [← sum_mul,sq]; rfl
  have q : (∑ i ∈ T, ∑ j ∈ T, E x 14 i j * induced x T j) = ∑ j ∈ T, induced x T j ^ 2 := by
    rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← p]; apply sum_congr rfl; intro i _; rw [Esymm]
  simp only [← mul_sum,sum_add_distrib,p,q] at h
  unfold induced at h ⊢; linarith only [h]

lemma deleteBound (x : Code 54) (i : I) : 2*deg x 14 i ≤ N x 14 ∧
    4*(∑ j, deg x 14 j ^ 2) ≤ 4*(deg x 14 i ^ 2+deg x 14 i)+
       (N x 14-2*deg x 14 i+10)*(N x 14-2*deg x 14 i) := by
  let T := univ.erase i
  have z (j : I) : 0 ≤ induced x T j := by apply sum_nonneg; intro k _; unfold E; split <;> decide
  have t (j : I) : induced x T j = deg x 14 j - E x 14 i j := by
    rw [Esymm,induced,deg]; exact sum_erase_eq_sub (mem_univ i)
  have s : (∑ j ∈ T, E x 14 i j) = deg x 14 i := by
    change induced x T i = _; rw [t]; simp [E,Dself]
  have a : (∑ j ∈ T, induced x T j) = N x 14-2*deg x 14 i := by
    simp only [t,sum_sub_distrib,s]; unfold T; rw [sum_erase_eq_sub (mem_univ i)]; unfold N; ring
  have h := sum_nonneg (s:=T) (fun j _ => z j)
  have p (j : I) (_ : j ∈ T) : deg x 14 j ^ 2 ≤ induced x T j ^ 2+2*induced x T j + E x 14 i j := by
    have e := t j; have y := z j; unfold E at e ⊢; split_ifs at e ⊢ <;> nlinarith only [y,e]
  have l := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,a,s] at l
  rw [show (∑ j ∈ T, deg x 14 j ^ 2) = (∑ j, deg x 14 j ^ 2) - deg x 14 i ^ 2 by exact sum_erase_eq_sub (mem_univ i)] at l
  have q := subSquare x T; rw [a] at q h
  exact ⟨by omega,by nlinarith only [l,q]⟩
end A25.EvenCase