import LeapsInBounds.Proofs.A25.Profile4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 54}

/-- Twice the sum of the two incident degrees counts every directed 14-edge at most once,
except for the two orientations of the given edge. -/
lemma edgeCharge14 (x : Code 54) (i j : I) (e : D x i j = 14) :
    2*(deg x 14 i + deg x 14 j) ≤ N x 14 + 2 := by
  have ne : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  let U : Finset I := {i,j}
  have l (v : I) (hv : v ∈ Uᶜ) : E x 14 i v + E x 14 j v ≤ deg x 14 v := by
    have a := sum_le_sum_of_subset_of_nonneg (f:=E x 14 v) (subset_univ U)
      (fun k _ _ => show 0 ≤ E x 14 v k by unfold E; split <;> decide)
    rw [Esymm x 14 i v,Esymm x 14 j v]; simpa [U,ne,deg] using a
  have h := sum_le_sum l
  have eq := sum_add_sum_compl U (fun v => E x 14 i v + E x 14 j v)
  have eq' := sum_add_sum_compl U (deg x 14)
  have s : ∑ v ∈ U, (E x 14 i v + E x 14 j v) = 2 := by
    have r : D x j i = 14 := by rw [Dsymm,e]
    simp [U,ne,E,Dself,e,r]
  rw [s,sum_add_distrib (s:=univ)] at eq
  have p : ∑ v ∈ U, deg x 14 v = deg x 14 i + deg x 14 j := by simp [U,ne]
  rw [p] at eq'; unfold N; unfold deg at *; unfold I at *; omega
lemma degreeSquare14 (x : Code 54) :
    4*(∑ i, deg x 14 i ^ 2) ≤ (N x 14 + 2)*N x 14 := by
  have f (i j : I) : 2*(E x 14 i j * deg x 14 i + E x 14 i j * deg x 14 j) ≤ (N x 14+2)*E x 14 i j := by
    unfold E; split
    · rename_i h; simpa using edgeCharge14 x i j h
    simp
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => f i j))
  have p (i : I) : ∑ j, E x 14 i j * deg x 14 i = deg x 14 i ^ 2 := by rw [← sum_mul,sq]; rfl
  have q : (∑ i, ∑ j, E x 14 i j * deg x 14 j) = ∑ j, deg x 14 j ^ 2 := by
    rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← p]; apply sum_congr rfl; intro i _; rw [Esymm]
  simp only [← mul_sum,sum_add_distrib,p,q] at h
  unfold N at h ⊢; unfold deg at h ⊢; linarith only [h]

lemma regular54 (g : Good x) (d : N x 18 = 270) (i : I) :
    deg x 18 i = 5 ∧ deg x 16 i ≤ 3 ∧ score x i = deg x 14 i ∧ H x i = 18-8*deg x 16 i-4*deg x 14 i := by
  have a (v : I) : deg x 18 v = 5 := by
    have z := single_le_sum (s:=univ) (f:=fun j => 5-deg x 18 j) (fun j _ => sub_nonneg.mpr (cap18 g j)) (mem_univ v)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at z
    have := cap18 g v; unfold N at d; omega
  have far (j : I) : D x i j < 20 := by
    by_contra! e
    by_cases p : D x i j = 20
    · have := edge20 g p; have := a i; have := a j; omega
    have n : i ≠ j := by rintro rfl; rw [Dself] at e; omega
    have := g i j n; have := (farIso g e).2.1 (by omega); have := a i; omega
  have z : score x i = deg x 14 i := by rw [solo x far,deficit,a]; ring
  refine ⟨a i,cap16 g (a i),z,?_⟩
  unfold score at z; rw [rowH g]; have := deg_nn x 20 i; have := deg_nn x 22 i; have := deg_nn x 24 i; have := a i; omega

theorem forcedCenter (g : Good x) (d : N x 18 = 270) (b : N x 14 ≤ 14) : ∃ i : I, deg x 16 i = 3 := by
  by_contra! bad
  have bound (i : I) : (H x i-2)*(H x i-18) ≤ 16*deg x 14 i ^ 2 + 64*deg x 14 i := by
    obtain ⟨_,c,_,r⟩ := regular54 g d i
    have u := deg_nn x 16 i; have v := deg_nn x 14 i; have := bad i
    rw [r]; rcases (show deg x 16 i = 0 ∨ deg x 16 i = 1 ∨ deg x 16 i = 2 by omega) with t|t|t <;> rw [t] <;> nlinarith
  have h : S x = N x 14 := sum_congr rfl (fun i _ => (regular54 g d i).2.2.1)
  have z : 0 ≤ N x 14 := sum_nonneg (fun i _ => deg_nn _ _ _)
  have v := (varianceCost g (by omega)).trans (sum_le_sum (s:=univ) (fun i _ => bound i))
  rw [h,sum_add_distrib,← mul_sum,← mul_sum,show (∑ i, deg x 14 i) = N x 14 from rfl] at v
  nlinarith only [v,b,degreeSquare14 x,mul_nonneg z (show 0 ≤ 14-N x 14 by omega)]

def fan (x : Code 54) (i : I) : Prop := deg x 16 i = 3 ∧ deg x 18 i = 5 ∧
    ∀ j, D x i j = 18 → deg x 18 j = 5 ∧
    ∀ v ∈ arms x j i, ∀ u, (u ∈ arms x i j ∨ D x i u = 16) → D x u v = 12

/-- Reduction from the original target; not an unconditional improved ceiling. -/
theorem fanOrDrop (bad : ¬ UpperBound 25 12 53) :
    ∃ y : Code 54, Good y ∧ 164 ≤ N y 18 ∧ N y 18 ≤ 270 ∧
      21 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
      (N y 18 < 270 ∨ 15 ≤ N y 14 ∨ ∃ i, fan y i) ∧
      (N y 18 = 270 → N y 14 = 0 → 10 ≤ fullCount y 3 ∧ (A y = 44 → 12 ≤ fullCount y 3)) := by
  obtain ⟨y,g,l,u,t⟩ := reduction53 bad
  refine ⟨y,g,l,u,t,?_,fun d b => (tenFull g d b).2⟩
  by_cases d : N y 18 < 270
  · exact .inl d
  by_cases b : 15 ≤ N y 14
  · exact .inr (.inl b)
  have e : N y 18 = 270 := by omega
  obtain ⟨i,c⟩ := forcedCenter g e (by omega)
  have a := (regular54 g e i).1
  refine .inr (.inr ⟨i,c,a,?_⟩)
  intro j r; have p := (regular54 g e j).1
  exact ⟨p,cleanBridge g r a p c⟩
end A25.EvenCase