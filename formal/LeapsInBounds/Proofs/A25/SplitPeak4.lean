import LeapsInBounds.Proofs.A25.Peak4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma splitCross (g : Good x) (e : 20 ≤ D x i j)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u) (z : x i a≠x j a) :
    24+2*(deg x 14 i+deg x 14 j) ≤ N x 14+(∑ v, residualD x v) ∨ 52 ≤ N x 14+2*Slack x+2*N x 20+2*N x 22 := by
  have y : X x i a≠X x j a := by
    unfold X;cases h : x i a <;> cases q : x j a <;> simp [h,q] at z ⊢ <;> decide
  have := Xpm x i a;have := Xpm x j a
  
  have n : ¬(i ∈ bank x a u ∧ j ∈ bank x a u) := by rw [onBank,onBank];omega
  rcases cornerSavedCross g e hu m l n (by rw [onBank,onBank];omega) with r|r
  · left
    let T := ({i,j} : Finset I)ᶜ
    change 24 ≤ ∑ v ∈ bank x a u ∩ T, savedCut x T (bank x a u) v at r
    have hi := cutBill x T (bank x a u)
    have le := sum_le_sum (s:=bank x a u ∩ T) fun k _ => savedBound x T (bank x a u) k
    have t : (∑ z ∈ T, ∑ v ∈ T, E x 14 z v)+2*(deg x 14 i+deg x 14 j)=N x 14 := farErase e
    omega
  exact .inr r
lemma splitPrice (g : Good x) (e : D x i j=20) (s : Slack x ≤ 2)
    (k : 10+Slack x+3*N x 22 < 2*parityCount x) :
    24+2*(deg x 14 i+deg x 14 j) ≤ N x 14+(∑ v, residualD x v) ∨ 52 ≤ N x 14+2*Slack x+2*N x 20+2*N x 22 := by
  obtain ⟨a,w,h,l,m,o,_⟩ := shieldPick g s (same x i j) (by rw [same_size,e];omega)
  exact splitCross g e.ge h m l (fun t => o (mem_filter.mpr ⟨mem_univ _,t⟩))
lemma splitLoad (g : Good x) (s : Slack x=0) (p : N x 14≤34)
    (q : N x 14+2*N x 20+2*N x 22<52) (k : 10+3*N x 22 < 2*parityCount x) :
    30+N x 20+N x 22 ≤ N x 14 := by
  obtain ⟨a,w,h,l,m,_,t⟩ := shieldPick g (by omega) ∅ (by simp;omega)
  have y (i j : I) (e : 20 ≤ D x i j) : i ∈ bank x a w ∨ j ∈ bank x a w := by
    rcases farKind g e with f|f
    · have := slackLe g i;have := slack20 g f;have := fiveTips20 g f;have := (slackCap g).1
      have := splitPrice g f (by omega) (by omega)
      exact peakBank g f (by omega) (by omega) h m
    have u : X x i a ≠ X x j a := by
      have := t i j f;unfold X;cases hi : x i a <;> cases hj : x j a <;> simp [hi,hj] at this ⊢ <;> decide
    rw [onBank,onBank];have := Xpm x i a;have := Xpm x j a;omega
  have := loadCover g y;have := pinIncidence g h l m;omega

end A25.EvenCase