import LeapsInBounds.Proofs.A25.MirrorResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma missPeak (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (r : i ∉ bank x a u) (t : j ∉ bank x a u) : 7 ≤ deg x 14 i+deg x 14 j := by
  have b := bankSize x a hu;rw [m] at b;rw [onBank] at r t
  have v : 8 ≤ 4*Z x i j a-(X x i a*s x a+X x j a*s x a) := by
    rw [sameBit];rcases hu with rfl|rfl <;> rcases Xpm x i a with p|p <;> rcases Xpm x j a with q|q <;>
      rw [p,q] <;> norm_num at * <;> omega
  have nn (c : J) (_ : c∈univ) : 0 ≤ 4*Z x i j c-(X x i c*s x c+X x j c*s x c) := by
    rw [sameBit];rcases Xpm x i c with p|p <;> rcases Xpm x j c with q|q <;>
      rcases flatCol g c with l|l|l <;> rw [p,q,l] <;> norm_num
  have w := v.trans (single_le_sum nn (mem_univ a))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sizeZ,e] at w
  have f : D x j i=20 := by rw [Dsymm,e]
  have y := ((isoInfo g e.ge).1 e).2;have z := ((isoInfo g f.ge).1 f).2
  have := sharp20 g e d;unfold H at y z;omega
noncomputable def netPin (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  pinLine x a u i-(if i ∈ bank x a u then 2*matched x i else 0)
lemma netPair (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (z : ∀ i j, D x i j=22 → x i a≠x j a) (i : I) :
    netPin x a u i+netPin x a u (mate x i)+crown x i+2*deg x 22 i ≤
    deg x 14 i+deg x 14 (mate x i)+4*slackV x i := by
  have p := pinPair g a u i;have h := crownFit g i;have y := crown01 x i
  unfold netPin
  rcases matchCases x i with ⟨r,t⟩|e
  · have := slackSolo t r;rw [r] at p ⊢;unfold matched;split <;> omega
  have t := (markedPay g e).1;have b := (markedPay g (show 20 ≤ D x (mate x i) i by rw [Dsymm];exact e)).1
  rw [t,b]
  rcases farKind g e with f|f
  · have := slack20 g f
    by_cases hi : i ∈ bank x a u
    · rw [ite_eq_left hi];split <;> omega
    by_cases hj : mate x i ∈ bank x a u
    · rw [ite_eq_left hj];split <;> omega
    rw [ite_eq_right hi,ite_eq_right hj]
    by_cases c : crown x i=0
    · omega
    have d : deg x 18 i+deg x 18 (mate x i)=5 := by unfold crown at c;split at c <;> omega
    have := missPeak g f d hu m hi hj
    unfold pinLine;rw [ite_eq_right hi,ite_eq_right hj];omega
  have := slack22 g f
  have v : X x i a ≠ X x (mate x i) a := by
    have := z _ _ f;unfold X;cases hi : x i a <;> cases hj : x (mate x i) a <;> simp [hi,hj] at this ⊢ <;> decide
  have b1 : i ∈ bank x a u ∨ mate x i ∈ bank x a u := by
    rw [onBank,onBank];have := Xpm x i a;have := Xpm x (mate x i) a;omega
  rcases b1 with l|l <;> rw [ite_eq_left l] <;> split <;> omega

end A25.EvenCase