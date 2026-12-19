import LeapsInBounds.Proofs.A25.Rate4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma soloRate (g : Good x) (v : I) (u : ∀ w, D x v w<20) : 
    7*burden x v+20*deficit x v ≤ 100*score x v ∧
    burden x v+32*deficit x v ≤ 72*score x v+2*(H x v+6) := by
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r v=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := u j;split <;> omega
  have t := rowH g v;rw [z 20 (by decide),z 22 (by decide),z 24 (by decide)] at t
  rw [solo x u];unfold deficit burden;have := cap18 g v;have := deg_nn x 14 v;have := cap16 g (i:=v)
  have := fourSolo g v;have := (hFloor g v).1;split <;> omega

lemma pairRate (g : Good x) (i : I) :
    7*(burden x i+burden x (mate x i))+20*(deficit x i+deficit x (mate x i)) ≤ 100*(score x i+score x (mate x i)) ∧
    (burden x i+burden x (mate x i))+32*(deficit x i+deficit x (mate x i)) ≤
      72*(score x i+score x (mate x i))+2*(H x i+H x (mate x i)+12) := by
  rcases matchCases x i with ⟨r,p⟩|u
  · rw [r];have := soloRate g i p;omega
  have z := positiveFar g u
  generalize hx : mate x i=j at *
  have n : i≠j := by rintro rfl; rw [Dself] at u;omega
  have a := isoInfo g u;have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact u);rw [Dsymm x j i] at b
  have := deg_nn x 14 i;have := deg_nn x 14 j;have := deg_nn x 16 i;have := deg_nn x 16 j
  have := deg_nn x 18 i;have := deg_nn x 18 j;have h := (hFloor g i).1;have k := (hFloor g j).1
  unfold burden deficit
  rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with y|y|y
  · obtain ⟨l,r⟩ := biasedFar g y
    obtain ⟨w,t⟩ := biasedFar g (i:=j) (j:=i) (by rw [Dsymm,y])
    obtain ⟨si,hi⟩ := a.1 y;obtain ⟨sj,hj⟩ := b.1 y
    rw [show score x i+score x j=14-3*(deg x 18 i+deg x 18 j)+deg x 14 i+deg x 14 j by omega]
    have proj := pairProjection x i j (-3);rw [y] at proj;have := (debtLower g).2.1
    have res := rate20 (deg x 18 i) (deg x 18 j) (deg x 16 i) (deg x 16 j) (deg x 14 i) (deg x 14 j) (H x i) (H x j) (by omega) r t (fourAt20 g y) (sharp20 g y) (edge20 g y).2.1 hi hj h k (fourBalance g y) (three20 g y) (by omega) (by omega)
    omega
  · have p := a.2.1 y;have q := b.2.1 y;rw [p.2,q.2,ite_eq_left rfl,ite_eq_left rfl]
    have := edge22 g y;have := cost22 g y
    have := tilted22 g y;have := tilted22 g (i:=j) (j:=i) (by rw [Dsymm,y])
    have := sixAt22 g y;have := sixAt22 g (i:=j) (j:=i) (by rw [Dsymm,y]);omega
  have p := a.2.2 y;have q := b.2.2 y;rw [p.2.1,q.2.1,ite_eq_left rfl,ite_eq_left rfl]
  have l := pairProjection x i j 6;rw [y] at l;have := (debtLower g).2.1
  have lim (v : I) : H x v ≤ 46 := by
    have t := signBudget x (X x v) (fun a => (Xsq x v a).le); have := normCap54 g;unfold H;omega
  have := lim i;have := lim j;omega

end A25.EvenCase
