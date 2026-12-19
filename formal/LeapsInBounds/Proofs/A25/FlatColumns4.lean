import LeapsInBounds.Proofs.A25.SideTax4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma flatCol (g : Good x) (a : J) : s x a= -2 ∨ s x a=0 ∨ s x a=2 := by
  have h := bankSize x a (u:=1) (.inl rfl);have k := bankSize x a (u:=-1) (.inr rfl)
  have := allBanks g a (u:=1) (.inl rfl);have := allBanks g a (u:=-1) (.inr rfl);omega
lemma flatGrid (g : Good x) : A x=4*parityCount x := by
  unfold A parityCount;rw [mul_sum];apply sum_congr rfl;intro a _
  have := s_eq x a;norm_num at this;unfold ev;rcases flatCol g a with t|t|t <;> rw [t] <;> norm_num <;> omega
lemma flatSum (g : Good x) (i j : I) : H x i+H x j ≤ 4*(25-D x i j) := by
  have l := sum_le_sum (s:=univ) (fun a _ => supportCell x i j a)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sizeZ] at l
  have v := flatGrid g;unfold A parityCount at v;unfold H;linarith! only [l,v]

lemma farCharges (g : Good x) (e : 20 ≤ D x i j) :
    2 ≤ score x i+score x j ∧
    (D x i j=20 → (deg x 18 i+deg x 18 j=5 → 4 ≤ score x i+score x j) ∧
      (score x i+score x j=2 → deg x 18 i+deg x 18 j=4 ∧ deg x 14 i+deg x 14 j=0 ∧ 7 ≤ deg x 16 i+deg x 16 j)) ∧
    (D x i j=22 → 5 ≤ score x i+score x j) := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have h := isoInfo g e;have t := isoInfo g (show 20 ≤ D x j i by rw [Dsymm];exact e);rw [Dsymm x j i] at t
  have := lengths g i j n;have := noLast g i j
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · have a := h.1 m;have b := t.1 m;have l := flatSum g i j;have d := fiveTips20 g m;have c := sharp20 g m
    have r := deg_nn x 14 i;have s := deg_nn x 14 j;norm_num at a b;omega
  have := h.2.1 m;have := t.2.1 m;have := fiveMarks g m;omega

lemma middleBill (g : Good x) (i : I) :
    5*(deg x 20 i+deg x 20 (mate x i))+10*(deg x 22 i+deg x 22 (mate x i)) ≤
      2*(deficit x i+deficit x (mate x i)) ∧
    2*(deg x 20 i+deg x 20 (mate x i))+5*(deg x 22 i+deg x 22 (mate x i)) ≤
      2*(score x i+score x (mate x i)) := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have zero (d : ℤ) (p : 20 ≤ d) : deg x d i=0 := by
      apply sum_eq_zero;intro j _;unfold E;have := z j;split <;> omega
    have := defPos4 g i;have := deg_nn x 14 i;rw [r,zero 20 (by decide),zero 22 (by decide),solo x z];omega
  generalize hj : mate x i=j at *
  have f := farIso g e;have h := farIso g (show 20 ≤ D x j i by rw [Dsymm];exact e);rw [Dsymm x j i] at h
  have := deg_nn x 20 i;have := deg_nn x 22 i;have := deg_nn x 24 i
  have := deg_nn x 20 j;have := deg_nn x 22 j;have := deg_nn x 24 j
  have y := degHere x i j;have z := degHere x j i;rw [Dsymm x j i] at z
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have := lengths g i j n;have := noLast g i j;have := farCharges g e;unfold deficit
  rcases (show D x i j=20 ∨ D x i j=22 by omega) with m|m
  · have := fiveTips20 g m;rw [m] at y z;omega
  rw [m] at y z;omega

theorem flatTotals (g : Good x) : 5*N x 20+10*N x 22 ≤ 2*(270-N x 18) ∧
    2*N x 20+5*N x 22 ≤ 2*S x ∧ N x 18 ≤ 264 := by
  have l := sum_le_sum (s:=univ) fun i _ => (middleBill g i).1
  have r := sum_le_sum (s:=univ) fun i _ => (middleBill g i).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,deficitSum4] at l
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g] at r
  have t := (middleTotals g).2.1;have z : 0 ≤ N x 22 := sum_nonneg fun i _ => deg_nn x 22 i
  have h := countEven x 18 (by decide);unfold N S at *;omega

end A25.EvenCase
