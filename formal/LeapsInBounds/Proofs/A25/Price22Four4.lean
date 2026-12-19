import LeapsInBounds.Proofs.A25.FiveMarks4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma fivePay (g : Good x) (s : 28 ≤ S x) : 5*N x 22 ≤ 2*(3*S x-(270-N x 18)) := by
  have row (v : I) : 5*deg x 22 v ≤ jointWaste x v := by
    by_cases a : deg x 22 v=0
    · rw [a];simpa using (jointNN g s v).1
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (shell x v 22).card by have := shell_card x v 22;omega)
    have e : D x v w=22 := (mem_filter.mp hw).2
    have u : 20 ≤ D x v w := by omega
    have b := isoInfo g u;have c := isoInfo g (i:=w) (j:=v) (by rw [Dsymm];exact u);rw [Dsymm x w v] at c
    have := b.2.1 e;have := c.2.1 e;have := fiveMarks g e;have := (farIso g u).1
    have := deg_nn x 20 v;have := deg_nn x 24 v
    unfold jointWaste waste deficit;rw [matchEq g u];omega
  have l := sum_le_sum (s:=univ) (fun v _ => row v)
  rw [← mul_sum,wasteSum g] at l;unfold N at *;unfold I at *;omega

lemma longDiscount (g : Good x) (s : 28 ≤ S x) (e : D x i j=22) :
    2*(cusp x i+cusp x j)+83 ≤ tribute x i+tribute x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have u : 20 ≤ D x i j := by omega
  have a := (isoInfo g u).2.1 e;have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact u)).2.1 (by rw [Dsymm,e])
  have h := (weightEq g i).1;have t := (weightEq g j).1
  obtain ⟨l,w⟩ := jointWeight g s u
  have q := conePair g i j 8 5 (by decide) (by simp [gap,n,e]) 13 (by decide);rw [e] at q
  have q0 := conePair g i j 6 5 (by decide) (by simp [gap,n,e]) 11 (by decide);rw [e] at q0
  have := cuspEven x i;have := cuspEven x j
  have hi := degHere x i j;have hj := degHere x j i;rw [e] at hi;rw [Dsymm,e] at hj
  have := fiveMarks g e;have := edge22 g e
  have := tilted22 g e;have := tilted22 g (i:=j) (j:=i) (by rw [Dsymm,e])
  unfold tribute deficit
  by_cases z : weightP x i+weightP x j ≤ 36
  · have k0 : (weightP x i+weightP x j)^2 ≤ 70*(weightP x i+weightP x j)-1224 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr z)]
    omega
  by_cases y : weightP x i+weightP x j ≤ 39
  · have k : (weightP x i+weightP x j)^2 ≤ 76*(weightP x i+weightP x j)-1443 := by
      nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-37 by omega) (sub_nonneg.mpr y)]
    omega
  have k : (weightP x i+weightP x j)^2 ≤ 88*(weightP x i+weightP x j)-1920 := by
    nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-40 by omega) (sub_nonneg.mpr w)]
  omega

theorem newCusp (g : Good x) (s : 28 ≤ S x) :
    2*cyc (gap x) (gap x) (gap x)+19*N x 22 ≤ 6*(A x+324+36*S x-16*(270-N x 18))+21*S x-38*(3*S x-(270-N x 18)) := by
  have h (i : I) : 2*(cusp x i+cusp x (mate x i))+41*(deg x 22 i+deg x 22 (mate x i)) ≤ tribute x i+tribute x (mate x i) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · have v : deg x 22 i=0 := by apply sum_eq_zero;intro j _;unfold E;have := z j;split <;> omega
      rw [r];have := cuspSolo g s z;omega
    generalize hx : mate x i=j at *
    have vi := (farIso g e).1;have vj := (farIso g (i:=j) (j:=i) (by rw [Dsymm];exact e)).1
    have hi := degHere x i j;have hj := degHere x j i;rw [Dsymm x j i] at hj
    have := deg_nn x 20 i;have := deg_nn x 20 j;have := deg_nn x 24 i;have := deg_nn x 24 j
    have n : i≠j := by intro y;rw [← y,Dself] at e;omega
    rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with y|y|y <;> rw [y] at hi hj
    · have := cuspTwenty g s y;omega
    · have := longDiscount g s y;omega
    have := cuspLong g s (i:=i) (j:=j) (by omega);omega
  have v := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g,cuspSum] at v
  simp only [tribute,deficit,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at v
  unfold S N;unfold I at *;omega

end A25.EvenCase