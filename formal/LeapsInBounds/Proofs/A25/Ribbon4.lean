import LeapsInBounds.Proofs.A25.RowCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v w : Fin m}

def ip (f h : J → ℤ) := ∑ a, f a * h a
lemma ipComm (f h : J → ℤ) : ip f h = ip h f := by simp only [ip,mul_comm]
def ribbon (x : Code m) (i u : Fin m) (a : J) := 6*X x i a + Y x i a + X x u a
lemma ipRibbon (x : Code m) (f : J → ℤ) (i u : Fin m) :
    ip f (ribbon x i u) = 6*ip f (X x i) + ip f (Y x i) + ip f (X x u) := by
  simp only [ribbon,ip,mul_add,mul_left_comm (f _) (6:ℤ),sum_add_distrib,← mul_sum]
lemma ipLine (x : Code m) (i j : Fin m) : ip (X x i) (X x j) = 25-2*D x i j := dot_dist _ _ _
lemma ipShell (x : Code m) (i j : Fin m) : ip (X x i) (Y x j) = ∑ t ∈ shell x j 18, dot x i t := rowVec _ _ _
lemma ribbonNorm (g : Good x) (p : deg x 18 i = 5) (e : D x i u = 18) :
    ip (ribbon x i u) (ribbon x i u) ≤ 336 := by
  have sz := (shell_card x i 18).trans p
  have t : ip (X x i) (Y x i) = -55 := by
    rw [ipShell]; have y (b : Fin m) (h : b ∈ shell x i 18) : dot x i b = -11 := by
      rw [dot_dist,(mem_filter.mp h).2]; decide
    rw [sum_congr rfl y,sum_const,nsmul_eq_mul,sz]; decide
  have r : ip (X x u) (Y x i) ≤ 29 := by
    have hu : u ∈ shell x i 18 := by simp [shell,e]
    have l (b : Fin m) (_ : b ∈ shell x i 18) : dot x u b ≤ 1 + if b=u then 24 else 0 := by
      split
      · subst b; rw [dot_dist,Dself]; decide
      · rename_i h; simpa using dotMax g (Ne.symm h)
    rw [ipShell]; apply (sum_le_sum l).trans; simp [sum_add_distrib,hu,sz]
  have b : ip (Y x i) (Y x i) ≤ 145 := by
    have l := vecBound g (shell x i 18); rw [sz] at l; simpa [Y,sq,ip] using l
  rw [ipRibbon,ipComm _ (X x i),ipComm _ (Y x i),ipComm _ (X x u),ipRibbon,ipRibbon,ipRibbon,
    ipComm (Y x i) (X x i),ipComm (Y x i) (X x u),ipLine,ipLine,ipLine,ipLine,Dself,Dself,Dsymm x u i,e]
  omega

lemma separate (x : Code m) (e : D x i j = 16) :
    Disjoint (shell x i 18) (shell x j 18) := by
  apply disjoint_left.mpr; intro t a b
  have d := (mem_filter.mp a).2; have f := (mem_filter.mp b).2
  have h := perimeter x i j t; omega
lemma offShell (g : Good x) (q : deg x 18 j = 5) (h : D x j i ≠ 18) :
    ip (X x i) (Y x j) ≤ 5 := by
  rw [ipShell]; exact (rowCap g (show i ∉ shell x j 18 by simp [shell,h])).trans_eq ((shell_card x j 18).trans q)
lemma ribbonCross (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (e : D x i j = 16)
    (h : D x i u = 18) (l : D x j v = 18) :
    ip (ribbon x i u) (ribbon x j v) ≤ -144 ∧
    ∀ a ∈ shell x i 18, ∀ b ∈ shell x j 18, ip (ribbon x i u) (ribbon x j v) ≤ -145 + dot x a b := by
  have s := (shell_card x i 18).trans p; have t := (shell_card x j 18).trans q
  have dis := separate x e
  have a : u ∈ shell x i 18 := by simp [shell,h]
  have b : v ∈ shell x j 18 := by simp [shell,l]
  have z : ip (Y x i) (Y x j) ≤ 25 := by have := crossBound g _ _ dis; rw [s,t] at this; exact this
  have k1 := offShell g p (show D x i j ≠ 18 by omega)
  have k2 := offShell g q (show D x j i ≠ 18 by rw [Dsymm];omega)
  have k3 := offShell g p (show D x i v ≠ 18 by have := perimeter x i j v; omega)
  have k4 := offShell g q (show D x j u ≠ 18 by have := perimeter x i j u; omega)
  have k5 : ip (X x i) (X x v) ≤ 1 := dotMax g (by rintro rfl; rw [Dsymm x i j] at e; omega)
  have k6 : ip (X x u) (X x j) ≤ 1 := dotMax g (by rintro rfl; omega)
  have k7 : ip (X x u) (X x v) ≤ 1 := dotMax g (by rintro rfl; exact disjoint_left.mp dis a b)
  simp only [ipRibbon,ipComm (ribbon x i u) (X x j),ipComm (ribbon x i u) (Y x j),ipComm (ribbon x i u) (X x v)]
  rw [ipComm (X x j) (X x i),ipLine x i j,e,ipComm (Y x j) (X x i),ipComm (Y x j) (Y x i),
    ipComm (Y x j) (X x u),ipComm (X x v) (X x i),ipComm (X x v) (X x u),ipComm (X x j) (X x u)]
  refine ⟨by omega,?_⟩
  intro r hr w hw; have y := crossDrop g dis hr hw; rw [s,t] at y
  change ip (Y x i) (Y x j) ≤ _ at y; omega
end A25.EvenCase