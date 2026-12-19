import LeapsInBounds.Proofs.A25.CrownCost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma active713 (g : Good x) :
    parityCount x=7 ∨ parityCount x=9 ∨ parityCount x=11 ∨ parityCount x=13 := by
  have := activeRange g;have := tariffPressure g;have b := budget32 g;have := cap250 g
  by_contra! h;rcases (show parityCount x=5 ∨ parityCount x=15 by omega) with c|c <;>
    rw [c] at b <;> norm_num at b <;> omega
lemma flatTight (g : Good x) (i j : I) (m : 4*(25-D x i j) ≤ H x i+H x j) (a : J) :
    X x i a*s x a+X x j a*s x a=4*Z x i j a := by
  have le (b : J) (_ : b ∈ univ) : X x i b*s x b+X x j b*s x b ≤ 4*Z x i j b := by
    rw [sameBit];rcases Xpm x i b with hi|hi <;> rcases Xpm x j b with hj|hj <;>
      rcases flatCol g b with v|v|v <;> rw [hi,hj,v] <;> norm_num
  have h := sum_le_sum le;have z := h
  rw [sum_add_distrib,← mul_sum,sizeZ] at z;unfold H at m
  apply (sum_eq_sum_iff_of_le le).mp _ a (mem_univ a)
  apply le_antisymm h;rw [sum_add_distrib,← mul_sum,sizeZ];exact m
lemma peakBank (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5)
    (b : deg x 14 i+deg x 14 j≤5) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) :
    i ∈ bank x a u ∨ j ∈ bank x a u := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have t := (isoInfo g e.ge).1 e;have r := (isoInfo g f.ge).1 f;have y := sharp20 g e d
  have h := flatTight g i j (by omega) a
  rw [sameBit] at h;rw [onBank,onBank];have q := bankSize x a hu;rw [m] at q
  rcases hu with rfl|rfl <;> rcases Xpm x i a with i'|i' <;> rcases Xpm x j a with j'|j' <;>
    rw [i',j'] at h ⊢ <;> norm_num at * <;> omega
lemma loadCover (g : Good x) (c : ∀ i j, 20 ≤ D x i j → i ∈ bank x a u ∨ j ∈ bank x a u) :
    N x 20+N x 22 ≤ 2*loadBank x a u := by
  let f (i : I) := if i ∈ bank x a u then matched x i else 0
  have p (i : I) (_ : i ∈ univ) : matched x i ≤ f i+f (mate x i) := by
    unfold f;rcases matchCases x i with ⟨t,y⟩|e
    · have := slackSolo y t;unfold matched;rw [t];split_ifs <;> omega
    have z := (markedPay g e).1;have v := (markedPay g (i:=mate x i) (j:=i) (by rw [Dsymm];exact e)).1
    rw [z,v];rcases c _ _ e with h|h <;> rw [ite_eq_left h] <;> split <;> omega
  have h := sum_le_sum p;rw [matchedTotal,pairSum g f] at h
  unfold f at h;rw [← sum_filter,filter_mem_eq_inter,univ_inter] at h;exact h

end A25.EvenCase