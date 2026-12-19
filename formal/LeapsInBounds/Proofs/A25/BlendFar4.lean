import LeapsInBounds.Proofs.A25.BlendFee4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma feeLong (g : Good x) (s : 26 ≤ S x) (e : D x i j=22) :
    2*(cusp x i+cusp x j) ≤ fee x i+fee x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have u : 20 ≤ D x i j := by omega
  have a := (isoInfo g u).2.1 e;have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact u)).2.1 (by rw [Dsymm,e])
  have h := (weightEq g i).1;have t := (weightEq g j).1
  obtain ⟨l,w⟩ := blendWeight g s u
  have q := conePair g i j 8 5 (by decide) (by simp [gap,n,e]) 13 (by decide);rw [e] at q
  have q0 := conePair g i j 6 5 (by decide) (by simp [gap,n,e]) 11 (by decide);rw [e] at q0
  have := cuspEven x i;have := cuspEven x j
  have hi := degHere x i j;have hj := degHere x j i;rw [e] at hi;rw [Dsymm,e] at hj
  have := fiveMarks g e;have := edge22 g e
  have := tilted22 g e;have := tilted22 g (i:=j) (j:=i) (by rw [Dsymm,e])
  unfold fee deficit
  by_cases z : weightP x i+weightP x j ≤ 36
  · have k0 : (weightP x i+weightP x j)^2 ≤ 69*(weightP x i+weightP x j)-1188 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr z)]
    omega
  by_cases y : weightP x i+weightP x j ≤ 39
  · have k : (weightP x i+weightP x j)^2 ≤ 76*(weightP x i+weightP x j)-1443 := by
      nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-37 by omega) (sub_nonneg.mpr y)]
    omega
  have k : (weightP x i+weightP x j)^2 ≤ 88*(weightP x i+weightP x j)-1920 := by
    nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-40 by omega) (sub_nonneg.mpr w)]
  omega

lemma feeLast (g : Good x) (s : 26 ≤ S x) (e : D x i j=24) :
    2*(cusp x i+cusp x j) ≤ fee x i+fee x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := (isoInfo g (show 20 ≤ D x i j by omega)).2.2 e
  have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e];decide)).2.2 (by rw [Dsymm,e])
  have h := (weightEq g i).1;have t := (weightEq g j).1
  have q := conePair g i j 5 6 (by decide) (by simp [gap,n,e]) 11 (by decide);rw [e] at q
  obtain ⟨l,w⟩ := blendWeight g s (show 20 ≤ D x i j by omega)
  have p := pairProjection x i j 4;rw [e] at p
  have v := scoreEq g;norm_num at v;have := (columns54 g).1
  have low : 36 ≤ weightP x i+weightP x j := by omega
  unfold fee deficit
  by_cases z : weightP x i+weightP x j=36
  · have eq : (weightP x i+weightP x j)^2=1296 := by rw [z];decide
    omega
  have k : (weightP x i+weightP x j)^2 ≤ 85*(weightP x i+weightP x j)-1776 := by
    nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-37 by omega) (sub_nonneg.mpr w)]
  omega

theorem blendPrice (g : Good x) (s : 26 ≤ S x) :
    2*cyc (gap x) (gap x) (gap x) ≤ 6*(A x+324)+135*S x-66*(270-N x 18) := by
  have h (i : I) : 2*(cusp x i+cusp x (mate x i)) ≤ fee x i+fee x (mate x i) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · rw [r];have := feeSolo g s z;omega
    have n : i≠mate x i := by intro a;rw [← a,Dself] at e;omega
    rcases (show D x i (mate x i)=20 ∨ D x i (mate x i)=22 ∨ D x i (mate x i)=24 by have := lengths g i _ n;omega) with y|y|y
    · exact feeTwenty g s y
    · exact feeLong g s y
    exact feeLast g s y
  have v := sum_le_sum (s:=univ) fun i _ => h i
  rw [← mul_sum,pairSum g,pairSum g,cuspSum] at v
  simp only [fee,deficit,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at v
  unfold S N;unfold I at *;omega

end A25.EvenCase
