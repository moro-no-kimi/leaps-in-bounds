import LeapsInBounds.Proofs.A25.CuspEven4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def tribute (x : Code 54) (i : I) := 6*(H x i+6+36*score x i-16*deficit x i)+21*score x i-38*(3*score x i-deficit x i)+22*deg x 22 i
lemma cuspSolo (g : Good x) (s0 : 28 ≤ S x) (u : ∀ j,D x i j<20) : 2*cusp x i ≤ tribute x i := by
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r i=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := u j;split <;> omega
  have eq := rowH g i;rw [z 20 (by decide),z 22 (by decide),z 24 (by decide)] at eq
  have s := solo x u;unfold deficit at s
  have h := (weightEq g i).1;have t := coneRow g i
  have pw : 0 ≤ weightP x i ∧ weightP x i ≤ 26 := by
    have := normCapS g;have := classLower x i;have := deg_nn x 14 i;have := deg_nn x 16 i;have := deg_nn x 18 i;omega
  have := cap18 g i;have := deg_nn x 14 i;have := cap16 g (i:=i)
  have := deg_nn x 22 i
  unfold tribute deficit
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

lemma jointWeight (g : Good x) (s : 28 ≤ S x) (e : 20 ≤ D x i j) :
    34 ≤ weightP x i+weightP x j ∧ weightP x i+weightP x j ≤ 48 := by
  have h := (weightEq g i).1;have t := (weightEq g j).1
  have := supportPay g e;have y := scoreEq g;norm_num at y
  have := (columns54 g).1;have := pairProjection x i j (-2);omega
lemma cuspTwenty (g : Good x) (s : 28 ≤ S x) (e : D x i j=20) :
    2*(cusp x i+cusp x j) ≤ tribute x i+tribute x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := (isoInfo g e.ge).1 e;have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e])).1 (by rw [Dsymm,e])
  have h := (weightEq g i).1;have t := (weightEq g j).1
  have q := conePair g i j 7 4 (by decide) (by simp [gap,n,e]) 11 (by decide);rw [e] at q
  obtain ⟨l,w⟩ := jointWeight g s e.ge
  have := deg_nn x 14 i;have := deg_nn x 14 j
  have f := fourAt20 g e;have := sharp20 g e;have := edge20 g e
  have := deg_nn x 22 i;have := deg_nn x 22 j
  unfold tribute deficit
  by_cases z : weightP x i+weightP x j ≤ 36
  · have k : (weightP x i+weightP x j)^2 ≤ 70*(weightP x i+weightP x j)-1224 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr z)]
    omega
  by_cases y : weightP x i+weightP x j ≤ 37
  · have k : (weightP x i+weightP x j)^2 ≤ 1369 := by nlinarith only [l,y]
    omega
  have k : (weightP x i+weightP x j)^2 ≤ 86*(weightP x i+weightP x j)-1824 := by
    nlinarith only [mul_nonneg (show 0 ≤ weightP x i+weightP x j-38 by omega) (sub_nonneg.mpr w)]
  rcases (show deg x 18 i+deg x 18 j ≤ 3 ∨ 4 ≤ deg x 18 i+deg x 18 j by omega) with m|m <;> omega

end A25.EvenCase