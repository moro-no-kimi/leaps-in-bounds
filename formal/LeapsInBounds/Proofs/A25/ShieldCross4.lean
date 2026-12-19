import LeapsInBounds.Proofs.A25.Shield4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma markedCross (g : Good x) (e : 20 ≤ D x i j) (d : 5 ≤ deg x 14 i+deg x 14 j)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u) (z : x i a≠x j a) :
    34 ≤ N x 14+(∑ v, residualD x v) ∨ 52 ≤ N x 14+4*(∑ v ∈ bank x a u, tired x v) := by
  have y : X x i a≠X x j a := by
    unfold X;cases h : x i a <;> cases q : x j a <;> simp [h,q] at z ⊢ <;> decide
  have := Xpm x i a;have := Xpm x j a
  
  have n : ¬(i ∈ bank x a u ∧ j ∈ bank x a u) := by rw [onBank,onBank];omega
  rcases localSavedCross g e hu m l n (by rw [onBank,onBank];omega) with r|r
  · left
    let T := ({i,j} : Finset I)ᶜ
    change 24 ≤ ∑ v ∈ bank x a u ∩ T, savedCut x T (bank x a u) v at r
    have hi := cutBill x T (bank x a u)
    have le := sum_le_sum (s:=bank x a u ∩ T) fun k _ => savedBound x T (bank x a u) k
    have t : (∑ z ∈ T, ∑ v ∈ T, E x 14 z v)+2*(deg x 14 i+deg x 14 j)=N x 14 := farErase e
    omega
  exact .inr r

lemma fivePrice (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5) :
    5 ≤ deg x 14 i+deg x 14 j := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have := sharp20 g e d;have := flatSum g i j;have v := (isoInfo g e.ge).1 e;have z := (isoInfo g f.ge).1 f
  norm_num at v z;omega

lemma hasD (x : Code 54) (d : ℤ) (n : 0 < N x d) : ∃ i j, D x i j=d := by
  by_contra! b;unfold N deg E at n;simp only [ite_eq_right (b _ _),sum_const_zero] at n;omega

lemma shieldLongPrice (g : Good x) (s : Slack x ≤ 2) (n : 0 < N x 22)
    (k : Slack x+3*N x 22 < 2*parityCount x) :
    34 ≤ N x 14+(∑ v, residualD x v) ∨ 56 ≤ N x 14+4*(∑ v, tired x v) := by
  obtain ⟨a,u,hu,l,m,_,t⟩ := shieldPick g s ∅ (by simpa using k)
  obtain ⟨i,j,e⟩ := hasD x 22 n
  have p : 20 ≤ D x i j := by omega
  have z := t i j e
  rcases markedCross g p (fiveMarks g e) hu m l z with r|r
  · exact .inl r
  right;by_cases b : i ∈ bank x a u
  · have := tiredOut g (show 20 ≤ D x j i by rw [Dsymm];exact p) (C:=bank x a u) (fun hj => z (sameSide b hj));omega
  have := tiredOut g p b;omega

lemma hasFive (g : Good x) (q : Slack x < N x 20) :
    ∃ i j, D x i j=20 ∧ deg x 18 i+deg x 18 j=5 := by
  by_contra! bad
  have r (v : I) (_ : v ∈ univ) : deg x 20 v ≤ slackV x v := by
    have := (slackRow g v).1
    rcases matchCases x v with ⟨m,z⟩|e
    · have := slackSolo z m;omega
    rcases farKind g e with h|h
    · have := slack20 g h;have := fiveTips20 g h;have := bad _ _ h;omega
    have := slack22 g h;omega
  exact (not_le.mpr q) (sum_le_sum r)
lemma shieldShortPrice (g : Good x) (s : Slack x ≤ 2) (n : Slack x < N x 20)
    (k : 10+Slack x+3*N x 22 < 2*parityCount x) :
    34 ≤ N x 14+(∑ v, residualD x v) ∨ 56 ≤ N x 14+4*(∑ v, tired x v) := by
  obtain ⟨i,j,e,d⟩ := hasFive g n
  obtain ⟨a,u,hu,l,m,w,_⟩ := shieldPick g s (same x i j) (by rw [same_size,e];omega)
  exact localCrossPrice g e d hu m l (fun t => w (mem_filter.mpr ⟨mem_univ _,t⟩))

end A25.EvenCase
