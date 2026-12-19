import LeapsInBounds.Proofs.A25.Bridge4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j u v : Fin m}

lemma armFlow (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5)
    (a : u ∈ arms x i j) :
    flow x i j u ≤ 2 ∧ ∀ v ∈ arms x j i, flow x i j u ≤ 1 + dot x u v := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have s := armSize e p; have t := armSize f q
  have nu := disjoint_left.mp (armDis g e p) a
  have h := rowCap g nu
  have r : ∑ z ∈ arms x i j, dot x u z ≤ 28 := by
    have l (z : Fin m) (_ : z ∈ arms x i j) : dot x u z ≤ 1 + if z=u then 24 else 0 := by
      split
      · subst z; rw [dot_dist,Dself]; decide
      · rename_i ne; simpa using dotMax g (Ne.symm ne)
    apply (sum_le_sum l).trans; simp [sum_add_distrib,a,s]
  rw [flowEq,dot_dist,dot_dist,Dsymm x u i,Dsymm x u j,(memArms.mp a).2,armDist g e p a]
  constructor
  · omega
  intro v b; have := rowDrop g nu b; omega

/-- No four-cycle of 18-edges can contain an edge saturated at both ends. -/
theorem noSquare (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5)
    (a : u ∈ arms x i j) (b : v ∈ arms x j i) : D x u v ≤ 16 := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have z := crossDrop g (armDis g e p) a b
  rw [armSize e p,armSize f q] at z
  have t := (armFlow g e p q a).2 v b
  have w := flowTest g e p q u
  unfold transfer at w; rw [dot_dist x u v] at z t; omega

lemma tailFlow (g : Good x) (e : D x i j = 18) (q : deg x 18 j = 5) (a : D x i u = 16) :
    flow x i j u ≤ -10 ∧ flow x i j u ≤ -13 + 3*dot x u j ∧
    (∀ v ∈ arms x j i, flow x i j u ≤ -11 + dot x u v) := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have ne : u ≠ j := by rintro rfl; omega
  have b : u ∉ arms x i j := by simp [memArms,a]
  have c : u ∉ arms x j i := by intro h; have := armDist g f q h; omega
  have s := rowCap g b; have t := rowCap g c
  have k := cap18 g i; have r := armSize f q
  have sz : ((arms x i j).card:ℤ) ≤ 4 := by
    have h : j ∈ shell x i 18 := by simp [shell,e]
    rw [arms,card_erase_of_mem h]; have := shell_card x i 18; omega
  have d := dotMax g ne
  rw [flowEq,dot_dist x u i,Dsymm x u i,a]
  refine ⟨by omega,by omega,?_⟩
  intro v y; have := rowDrop g c y; omega

/-- One 16-neighbor at either end leaves at most one 14-incidence across the arms. -/
theorem oneCross (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5)
    (a : D x i u = 16) : D x j u = 12 ∧ 12 ≤ transfer x i j ∧
    ∀ w ∈ arms x i j, ∀ v ∈ arms x j i, D x w v ≤ 14 := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have t := tailFlow g e q a; have w := flowTest g e p q u; have l := (normBridge g e p q).2
  have ne : j ≠ u := by rintro rfl; omega
  have z := g j u ne
  rw [dot_dist x u j,Dsymm x u j] at t
  refine ⟨by omega,by omega,?_⟩
  intro r b v c
  have y := crossDrop g (armDis g e p) b c
  rw [armSize e p,armSize f q,dot_dist] at y
  unfold transfer at w; omega

lemma mixedSign (g : Good x) (p : deg x 18 i = 5) (c : deg x 16 i = 3) :
    ∑ k, (3*X x i k + Y x i k + vec x (shell x i 16) k)^2 ≤ 25 := by
  let S := shell x i 18; let T := shell x i 16
  have n : (S.card:ℤ)=5 := (shell_card x i 18).trans p
  have t : (T.card:ℤ)=3 := (shell_card x i 16).trans c
  have h := (mixed g p (Subset.refl T) 3 1 (by right; omega)).2
  have a (z : Fin m) (hz : z ∈ S) : dot x i z = -11 := by rw [dot_dist,(mem_filter.mp hz).2]; decide
  have b (z : Fin m) (hz : z ∈ T) : dot x i z = -7 := by rw [dot_dist,(mem_filter.mp hz).2]; decide
  have l := vecBound g S; have r := vecBound g T; rw [n] at l; rw [t] at r
  have eq (k : J) : (3*X x i k + vec x S k + vec x T k)^2 = 9 + vec x S k ^ 2 + vec x T k ^ 2 +
      6*(X x i k*vec x S k) + 6*(X x i k*vec x T k) + 2*(vec x S k*vec x T k) := by
    nlinarith only [Xsq x i k]
  change ∑ k, (3*X x i k + vec x S k + vec x T k)^2 ≤ 25
  change ∑ k, vec x S k * vec x T k = 15 at h
  simp only [eq,sum_add_distrib,← mul_sum,rowVec,sum_congr rfl a,sum_congr rfl b,h,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_ofNat,n,t]; omega
lemma centerFlow (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5) :
    flow x i j i = 2 ∧ flow x i j j = 2 := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have a := armDot g e p; have b := armDot g f q
  rw [flowEq,flowEq,dot_dist,dot_dist,dot_dist,dot_dist,e,f,Dself,Dself]; omega
lemma sumFlow (x : Code m) (i j : Fin m) (T : Finset (Fin m)) :
    (∑ k, vec x T k * bridge x i j k) = ∑ z ∈ T, flow x i j z := by
  simp only [vec,sum_mul,flow]; rw [sum_comm]

/-- All four second-level leaves are clean to all seven other tips. -/
theorem cleanBridge (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5)
    (c : deg x 16 i = 3) : ∀ v ∈ arms x j i, ∀ u, (u ∈ arms x i j ∨ D x i u = 16) → D x u v = 12 := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have s := armSize e p; have t := armSize f q
  have n := (shell_card x i 18).trans p; have r := (shell_card x i 16).trans c
  have odd (k : J) : (3*X x i k + Y x i k + vec x (shell x i 16) k) % 2 = 1 := by
    unfold Y; have := vecParity x (shell x i 18) k; have := vecParity x (shell x i 16) k
    rcases Xpm x i k with a|a <;> omega
  have z := bridgeTest g e p q _ odd (mixedSign g p c)
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,Y,sumFlow] at z
  change 2 ≤ transfer x i j + (3*flow x i j i + (∑ u ∈ shell x i 18, flow x i j u) + ∑ u ∈ shell x i 16, flow x i j u) at z
  have y := centerFlow g e p q
  have l := (normBridge g e p q).2
  have a (u : Fin m) (hu : u ∈ shell x i 18) : flow x i j u ≤ 2 := by
    by_cases h : u=j
    · subst u; omega
    exact (armFlow g e p q (mem_erase.mpr ⟨h,hu⟩)).1
  have b (u : Fin m) (hu : u ∈ shell x i 16) : flow x i j u ≤ -10 := (tailFlow g e q (mem_filter.mp hu).2).1
  have k := sum_le_sum a; have d := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,n] at k; rw [sum_const,nsmul_eq_mul,r] at d
  intro v hv u hu
  rcases hu with w|w
  · have h := crossDrop g (armDis g e p) w hv
    rw [s,t,dot_dist] at h
    have ne : u ≠ v := by rintro rfl; exact disjoint_left.mp (armDis g e p) w hv
    have := g u v ne; unfold transfer at z; omega
  · have ne : u ≠ v := by rintro rfl; have := armDist g f q hv; omega
    have m1 : u ∈ shell x i 16 := by simp [shell,w]
    have h := sum_le_sum (s:=(shell x i 16).erase u) (fun a ha => b a (mem_of_mem_erase ha))
    rw [sum_erase_eq_sub m1,sum_const,nsmul_eq_mul,card_erase_of_mem m1] at h
    have h1 : (((shell x i 16).card - 1 : ℕ):ℤ) = 2 := by omega
    rw [h1] at h
    have z1 := (tailFlow g e q w).2.2 v hv; rw [dot_dist] at z1; have := g u v ne; omega
end A25.EvenCase