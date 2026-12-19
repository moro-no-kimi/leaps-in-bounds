import LeapsInBounds.Proofs.A25.Mixed4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j u v : Fin m}

def arms (x : Code m) (i j : Fin m) := (shell x i 18).erase j
lemma memArms : u ∈ arms x i j ↔ u ≠ j ∧ D x i u = 18 := by simp [arms,shell]
lemma armSize (e : D x i j = 18) (p : deg x 18 i = 5) : ((arms x i j).card:ℤ) = 4 := by
  have h : j ∈ shell x i 18 := by simp [shell,e]
  rw [arms,card_erase_of_mem h]; have := shell_card x i 18; omega
lemma armDist (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (a : u ∈ arms x i j) :
    D x j u = 12 := starClean g i p j u e (memArms.mp a).2 (memArms.mp a).1.symm
lemma armDis (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) :
    Disjoint (arms x i j) (arms x j i) := by
  apply disjoint_left.mpr; intro z a b; have := armDist g e p a; have := (memArms.mp b).2; omega
lemma armDot (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) :
    (∑ z ∈ arms x i j, dot x i z) = -44 ∧ (∑ z ∈ arms x i j, dot x j z) = 4 := by
  have a (z : Fin m) (hz : z ∈ arms x i j) : dot x i z = -11 := by rw [dot_dist,(memArms.mp hz).2]; decide
  have b (z : Fin m) (hz : z ∈ arms x i j) : dot x j z = 1 := by rw [dot_dist,armDist g e p hz]; decide
  rw [sum_congr rfl a,sum_congr rfl b]; simp [armSize e p]
lemma rowCap (g : Good x) {S : Finset (Fin m)} (w : i ∉ S) :
    ∑ z ∈ S, dot x i z ≤ (S.card:ℤ) := by
  simpa using (sum_le_sum (fun z hz => dotMax g (show i ≠ z by rintro rfl; contradiction)) (s:=S))
lemma rowDrop (g : Good x) {S : Finset (Fin m)} (w : i ∉ S) (a : u ∈ S) :
    ∑ z ∈ S, dot x i z ≤ (S.card:ℤ) - 1 + dot x i u := by
  have b := rowCap g (S:=S.erase u) (by simp [w]) (i:=i)
  rw [sum_erase_eq_sub a,card_erase_of_mem a] at b; have := card_pos.mpr ⟨u,a⟩; omega
lemma crossDrop (g : Good x) {S T : Finset (Fin m)} (w : Disjoint S T) (a : u ∈ S) (b : v ∈ T) :
    ∑ k, vec x S k * vec x T k ≤ (S.card:ℤ)*T.card - 1 + dot x u v := by
  rw [crossVec]
  have c (z : Fin m) (hz : z ∈ S) : ∑ t ∈ T, dot x z t ≤ (T.card:ℤ) + (if z=u then dot x u v - 1 else 0) := by
    have r : z ∉ T := disjoint_left.mp w hz
    split
    · rename_i h; subst z; have := rowDrop g r b; omega
    simpa using rowCap g r
  apply (sum_le_sum c).trans; simp [sum_add_distrib,a]; omega

def bridge (x : Code m) (i j : Fin m) (k : J) :=
  3*X x i k + 3*X x j k + vec x (arms x i j) k + vec x (arms x j i) k
def flow (x : Code m) (i j v : Fin m) := ∑ k, X x v k * bridge x i j k
def transfer (x : Code m) (i j : Fin m) := ∑ k, vec x (arms x i j) k * vec x (arms x j i) k
lemma flowEq (x : Code m) (i j v : Fin m) : flow x i j v = 3*dot x v i + 3*dot x v j +
    (∑ z ∈ arms x i j, dot x v z) + ∑ z ∈ arms x j i, dot x v z := by
  simp only [flow,bridge,mul_add,mul_left_comm (X x v _) (3:ℤ),sum_add_distrib,← mul_sum,rowVec,dot]
lemma normBridge (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5) :
    (∑ k, bridge x i j k ^ 2) ≤ 2*transfer x i j - 4 ∧ transfer x i j ≤ 16 := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  let S := arms x i j; let T := arms x j i
  have a := armSize e p; have b := armSize f q
  have u := armDot g e p; have v := armDot g f q
  have c := vecBound g S; have d := vecBound g T; have h := crossBound g S T (armDis g e p)
  change (S.card:ℤ)=4 at a; change (T.card:ℤ)=4 at b
  rw [a] at c h; rw [b] at d h
  have eq (k : J) : bridge x i j k ^ 2 = 18 + 18*(X x i k * X x j k) +
      6*(X x i k * vec x S k) + 6*(X x j k * vec x S k) +
      6*(X x i k * vec x T k) + 6*(X x j k * vec x T k) +
      vec x S k ^ 2 + vec x T k ^ 2 + 2*(vec x S k * vec x T k) := by
    unfold bridge; unfold S T; nlinarith only [Xsq x i k,Xsq x j k]
  have t : ∑ k, X x i k * X x j k = -11 := by change dot x i j = _; rw [dot_dist,e]; decide
  unfold transfer; unfold S T at *
  simp only [eq,sum_add_distrib,← mul_sum,rowVec,t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; omega
lemma bridgeTest (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5)
    (w : J → ℤ) (par : ∀ k, w k % 2 = 1) (norm : ∑ k, w k ^ 2 ≤ 25) :
    2 ≤ transfer x i j + ∑ k, w k * bridge x i j k := by
  have f : D x j i = 18 := by rw [Dsymm,e]
  have h (k : J) : 1 ≤ w k ^ 2 + 2*(w k*bridge x i j k) + bridge x i j k ^ 2 := by
    rw [← mul_assoc,← add_sq]; apply sq_ge_one_of_odd
    have := vecParity x (arms x i j) k; have := vecParity x (arms x j i) k
    have := armSize e p; have := armSize f q; have := par k
    unfold bridge; rcases Xpm x i k with a|a <;> rcases Xpm x j k with b|b <;> omega
  have z := sum_le_sum (s:=univ) (fun k _ => h k)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at z
  have := (normBridge g e p q).1; omega
lemma flowTest (g : Good x) (e : D x i j = 18) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (v : Fin m) :
    2 ≤ transfer x i j + flow x i j v := by
  apply bridgeTest g e p q (X x v)
  · intro k; rcases Xpm x v k with a|a <;> omega
  simp [Xsq]
end A25.EvenCase
