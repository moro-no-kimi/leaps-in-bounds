import LeapsInBounds.Proofs.A25.ConeToll4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma cuspLong (g : Good x) (s : 28 ≤ S x) (e : 22 ≤ D x i j) :
    2*(cusp x i+cusp x j) ≤ tribute x i+tribute x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have u : 20 ≤ D x i j := by omega
  have a := isoInfo g u;have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact u);rw [Dsymm x j i] at b
  have h := (weightEq g i).1;have t := (weightEq g j).1
  obtain ⟨l,w⟩ := jointWeight g s u
  have k : (weightP x i+weightP x j)^2 ≤ 82*(weightP x i+weightP x j)-1632 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr w)]
  have := deg_nn x 22 i;have := deg_nn x 22 j
  unfold tribute deficit
  rcases (show D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with y|y
  · have q := conePair g i j 6 5 (by decide) (by simp [gap,n,y]) 11 (by decide);rw [y] at q
    have z := conePair g i j 8 5 (by decide) (by simp [gap,n,y]) 13 (by decide);rw [y] at z
    have := cuspEven x i;have := cuspEven x j
    have hi := degHere x i j;have hj := degHere x j i;rw [y] at hi;rw [Dsymm,y] at hj
    have := a.2.1 y;have := b.2.1 y;have := cost22 g y;have := edge22 g y
    have := tilted22 g y;have := tilted22 g (i:=j) (j:=i) (by rw [Dsymm,y])
    by_cases m : weightP x i+weightP x j ≤ 36
    · have k2 : (weightP x i+weightP x j)^2 ≤ 70*(weightP x i+weightP x j)-1224 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m)]
      omega
    by_cases r : weightP x i+weightP x j ≤ 38
    · have k1 : (weightP x i+weightP x j)^2 ≤ 72*(weightP x i+weightP x j)-1292 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
      omega
    by_cases m1 : weightP x i+weightP x j ≤ 41
    · have k3 : (weightP x i+weightP x j)^2 ≤ 79*(weightP x i+weightP x j)-1558 := by
        nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-38 by omega) (sub_nonneg.mpr m1)]
      omega
    omega
  have q := conePair g i j 5 6 (by decide) (by simp [gap,n,y]) 11 (by decide);rw [y] at q
  have := a.2.2 y;have := b.2.2 y
  have p := pairProjection x i j 4;rw [y] at p;have v := scoreEq g;norm_num at v;have := (columns54 g).1
  by_cases m : weightP x i+weightP x j ≤ 36
  · have kk : (weightP x i+weightP x j)^2 ≤ 70*(weightP x i+weightP x j)-1224 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m)]
    omega
  omega

theorem cuspBound (g : Good x) (s : 28 ≤ S x) :
    2*cyc (gap x) (gap x) (gap x) ≤ 6*(A x+324+36*S x-16*(270-N x 18))+21*S x-38*(3*S x-(270-N x 18))+22*N x 22 := by
  have h (i : I) : 2*(cusp x i+cusp x (mate x i)) ≤ tribute x i+tribute x (mate x i) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · rw [r];have := cuspSolo g s z;omega
    have n : i≠mate x i := by intro a;rw [← a,Dself] at e;omega
    rcases (show D x i (mate x i)=20 ∨ 22 ≤ D x i (mate x i) by have := lengths g i _ n;omega) with y|y
    · exact cuspTwenty g s y
    exact cuspLong g s y
  have v := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← mul_sum,pairSum g,pairSum g,cuspSum] at v
  simp only [tribute,deficit,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at v
  unfold S N;unfold I at *;omega

end A25.EvenCase