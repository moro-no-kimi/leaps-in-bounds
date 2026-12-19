import LeapsInBounds.Proofs.A25.BlendCost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def fee (x : Code 54) (i : I) := 6*H x i+36+135*score x i-66*deficit x i
lemma feeSolo (g : Good x) (s0 : 26 ≤ S x) (u : ∀ j,D x i j<20) : 2*cusp x i ≤ fee x i := by
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r i=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := u j;split <;> omega
  have eq := rowH g i;rw [z 20 (by decide),z 22 (by decide),z 24 (by decide)] at eq
  have s := solo x u;unfold deficit at s
  have h := (weightEq g i).1;have t := coneRow g i
  have pw : 0 ≤ weightP x i ∧ weightP x i ≤ 26 := by
    have := normCapS g;have := classLower x i;have := deg_nn x 14 i;have := deg_nn x 16 i;have := deg_nn x 18 i;omega
  have := cap18 g i;have := deg_nn x 14 i;have := cap16 g (i:=i)
  have := deg_nn x 22 i
  unfold fee deficit
  by_cases r : score x i=0
  · by_cases f : deg x 16 i=3
    · have k := cleanCusp g (i:=i) (by omega) f (by omega) u;omega
    have k := mildCusp g (i:=i) (by omega) (by omega) (by omega) u;omega
  have y : weightP x i^2 ≤ 26*weightP x i := by nlinarith only [mul_nonneg pw.1 (sub_nonneg.mpr pw.2)]
  by_cases r1 : score x i=1
  · have y1 : weightP x i^2 ≤ 22*weightP x i := by
      nlinarith only [mul_nonneg pw.1 (show 0 ≤ 22-weightP x i by omega)]
    omega
  omega

lemma blendWeight (g : Good x) (s : 26 ≤ S x) (e : 20 ≤ D x i j) :
    33 ≤ weightP x i+weightP x j ∧ weightP x i+weightP x j ≤ 48 := by
  have h := (weightEq g i).1;have t := (weightEq g j).1
  have := supportPay g e;have y := scoreEq g;norm_num at y
  have := (columns54 g).1;have := pairProjection x i j (-2);omega
lemma feeTwenty (g : Good x) (s : 26 ≤ S x) (e : D x i j=20) :
    2*(cusp x i+cusp x j) ≤ fee x i+fee x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := (isoInfo g e.ge).1 e;have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e])).1 (by rw [Dsymm,e])
  have h := (weightEq g i).1;have t := (weightEq g j).1
  have q := conePair g i j 7 4 (by decide) (by simp [gap,n,e]) 11 (by decide);rw [e] at q
  obtain ⟨l,w⟩ := blendWeight g s e.ge
  have := deg_nn x 14 i;have := deg_nn x 14 j
  have f := fourAt20 g e;have := sharp20 g e;have := edge20 g e
  have := deg_nn x 22 i;have := deg_nn x 22 j
  unfold fee deficit
  have q0 := conePair g i j 6 4 (by decide) (by simp [gap,n,e]) 10 (by decide);rw [e] at q0
  have := cuspEven x i;have := cuspEven x j
  have y := eightBlend g e
  by_cases z : weightP x i+weightP x j ≤ 36
  · have k : (weightP x i+weightP x j)^2 ≤ 69*(weightP x i+weightP x j)-1188 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr z)]
    by_cases dl : deg x 18 i+deg x 18 j=4 ∧ deg x 16 i+deg x 16 j=8 ∧ deg x 14 i+deg x 14 j=0
    · have := y dl.1 dl.2.1 dl.2.2;omega
    by_cases w0 : weightP x i+weightP x j=34
    · have vv : (weightP x i+weightP x j)^2=1156 := by rw [w0];decide
      omega
    omega
  have k : (weightP x i+weightP x j)^2 ≤ 85*(weightP x i+weightP x j)-1776 := by
    nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-37 by omega) (sub_nonneg.mpr w)]
  rcases (show deg x 18 i+deg x 18 j ≤ 3 ∨ 4 ≤ deg x 18 i+deg x 18 j by omega) with m|m <;> omega

end A25.EvenCase