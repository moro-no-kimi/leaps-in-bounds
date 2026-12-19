import LeapsInBounds.Proofs.A25.Pivot4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v : Fin m} {a : J}

def tips (x : Code m) (i j k : Fin m) := (shell x i 18 ∪ shell x j 18) ∪ shell x k 18
lemma tipSum (x : Code m) (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16)
    (F : Fin m → ℤ) : ∑ u ∈ tips x i j k, F u =
    (∑ u ∈ shell x i 18, F u) + (∑ u ∈ shell x j 18, F u) + ∑ u ∈ shell x k 18, F u := by
  rw [tips,sum_union (disjoint_union_left.mpr ⟨separate x f,separate x h⟩),sum_union (separate x e)]
lemma tollBase (g : Good x) (n : v ∉ shell x i 18) :
    6*(∑ u ∈ shell x i 18, E x 18 u v) ≤ toll x i v ∧
    (0 < toll x i v → 4 ≤ toll x i v + 2*∑ u ∈ shell x i 18, E x 14 u v) := by
  have l (u : Fin m) (hu : u ∈ shell x i 18) : 6*E x 18 u v ≤ delta x u v ∧
      0 ≤ delta x u v + 2*E x 14 u v ∧ (0 < delta x u v → 4 ≤ delta x u v + 2*E x 14 u v) := by
    have := g u v (by rintro rfl; contradiction); unfold E delta; split_ifs <;> omega
  constructor
  · rw [mul_sum]; exact sum_le_sum (fun u hu => (l u hu).1)
  intro t
  obtain ⟨u,hu,d⟩ : ∃ u ∈ shell x i 18, 0 < delta x u v := by
    by_contra! a; exact t.not_ge (sum_nonpos a)
  unfold toll; rw [mul_sum,← sum_add_distrib]
  exact ((l u hu).2.2 d).trans (single_le_sum (f:=fun u => delta x u v + 2*E x 14 u v) (fun b hb => (l b hb).2.1) hu)
lemma hitArith (a b c l n r s t w : ℤ) (sl : 0 ≤ s) (tl : 0 ≤ t) (wl : 0 ≤ w)
    (la : 6*l ≤ a) (nb : 6*n ≤ b) (rc : 6*r ≤ c)
    (al' : 0 < a → 4 ≤ a+2*s) (bl' : 0 < b → 4 ≤ b+2*t) (cl' : 0 < c → 4 ≤ c+2*w)
    (ma : 2 ≤ a) (mb : 2 ≤ b) (mc : 2 ≤ c) (tot : a+b+c ≤ 12) : l+n+r ≤ s+t+w := by
  have := al' (by omega); have := bl' (by omega); have := cl' (by omega); omega
lemma epos (x : Code m) (S : Finset (Fin m)) (v : Fin m) (d : ℤ) : 0 ≤ ∑ u ∈ S, E x d u v := by
  apply sum_nonneg; intro u _; unfold E; split <;> decide

def bright (x : Code m) (i j k : Fin m) (a : J) :=
  univ.filter (fun v => v ≠ i ∧ v ≠ j ∧ v ≠ k ∧ X x v a = X x i a)
lemma brightToll (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (r : deg x 18 k = 5)
    (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16) :
    ∃ a, X x j a = X x i a ∧ X x k a = X x i a ∧ ∀ z ∈ bright x i j k a, z ∉ tips x i j k →
      ∑ t ∈ tips x i j k, E x 18 t z ≤ ∑ t ∈ tips x i j k, E x 14 t z := by
  obtain ⟨_,a,u,v,w,b,c,du,dv,dw,eq⟩ := triangleProjection g p q r e f h
  refine ⟨a,b,c,?_⟩; intro z hz out
  obtain ⟨ni,nj,nk,sgn⟩ := (mem_filter.mp hz).2
  simp only [tips,mem_union,not_or] at out
  have iz := g i z ni.symm; have jz := g j z nj.symm; have kz := g k z nk.symm
  have uz := g u z (by rintro rfl; exact out.1.1 (by simp [shell,du]))
  have vz := g v z (by rintro rfl; exact out.1.2 (by simp [shell,dv]))
  have wz := g w z (by rintro rfl; exact out.2 (by simp [shell,dw]))
  have tot := eq (X x z)
  have y : ip (X x z) (tri x i j k u v w) = ip (X x z) (ribbon x i u) + ip (X x z) (ribbon x j v) +
      ip (X x z) (ribbon x k w) := by simp only [ip,tri,mul_add,sum_add_distrib]
  rw [y,excessRibbon x p,excessRibbon x q,excessRibbon x r,sgn,mul_assoc,← sq,Xsq] at tot
  change 12-(2*(6*(D x i z-12)+(D x u z-12)+toll x i z)) +
    (12-2*(6*(D x j z-12)+(D x v z-12)+toll x j z)) + (12-2*(6*(D x k z-12)+(D x w z-12)+toll x k z)) = _ at tot
  have ai := tollBase g out.1.1; have aj := tollBase g out.1.2; have ak := tollBase g out.2
  have li := epos x (shell x i 18) z 18; have lj := epos x (shell x j 18) z 18; have lk := epos x (shell x k 18) z 18
  rw [tipSum x e f h,tipSum x e f h]
  by_cases ns : D x i z + D x j z + D x k z = 36
  · have t := pivotToll g p e f h z
    have t' := pivotToll g q (by rw [Dsymm,e] : D x j i=16) h f z
    have t'' := pivotToll g r (by rw [Dsymm,f] : D x k i=16) (by rw [Dsymm,h] : D x k j=16) e z
    unfold delta at t t' t''
    exact hitArith _ _ _ _ _ _ _ _ _ (epos _ _ _ _) (epos _ _ _ _)
      (epos _ _ _ _) ai.1 aj.1 ak.1 ai.2 aj.2 ak.2 (by omega) (by omega) (by omega) (by omega)
  have := epos x (shell x i 18) z 14; have := epos x (shell x j 18) z 14; have := epos x (shell x k 18) z 14; omega

end A25.EvenCase