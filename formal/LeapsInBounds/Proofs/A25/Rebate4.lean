import LeapsInBounds.Proofs.A25.HighPair4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma smallFar (g : Good x) (u : S x ≤ 2) (v : I) (e : 20 ≤ D x v (mate x v)) :
    0 ≤ H x v + H x (mate x v) ∧ 34 ≤ H x v+H x (mate x v)+14*posScore x v := by
  have l := posOne g u v e
  unfold posScore at *; generalize hx : mate x v = w at *
  have n : v≠w := by rintro rfl;rw [Dself] at e;omega
  have a := isoInfo g e; have b := isoInfo g (i:=w) (j:=v) (by rw [Dsymm];exact e)
  rw [Dsymm x w v] at b
  have := deg_nn x 14 v;have := deg_nn x 14 w
  rcases (show D x v w=20 ∨ D x v w=22 ∨ D x v w=24 by have := lengths g v w n;omega) with y|y|y
  · obtain ⟨s,t⟩ := a.1 y; obtain ⟨p,q⟩ := b.1 y
    have := edge20 g y;have := fourAt20 g y;have := sharp20 g y;omega
  · have := a.2.1 y;have := b.2.1 y;have := cost22 g y;omega
  have := a.2.2 y;have := b.2.2 y;have h := pairProjection x v w 6; rw [y] at h;have := (debtLower g).2.1;omega
lemma soloRebate (g : Good x) (v : I) (u : ∀ w, D x v w<20) : -6-H x v ≤ 14*score x v := by
  have := classLower x v;have := normCap54 g
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r v=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := u j;split <;> omega
  have t := rowH g v; rw [z 20 (by decide),z 22 (by decide),z 24 (by decide)] at t
  rw [solo x u];unfold deficit;have := cap18 g v;have := deg_nn x 14 v;have := cap16 g (i:=v);omega
lemma shellRebate (g : Good x) (e : D x i j=20) (h : 40 ≤ H x i+H x j) (u : S x ≤ 2) :
    -(6:ℤ)*((both x i j 18).card:ℤ)-42 ≤ ∑ v ∈ both x i j 18, H x v := by
  let T := both x i j 18
  let f (v : I) := if v ∈ T then -6-H x v else 0
  have l (v : I) (hv : v ∈ T) : H x (mate x v) ≤ 40 := by
    have ni : v ≠ i := by have := inBoth.mp hv; rintro rfl;rw [Dself,Dsymm x j v] at this;omega
    have nj : v ≠ j := by have := inBoth.mp hv; rintro rfl;rw [Dself] at this;omega
    apply highLimit g e h
    · intro y; have t := invM g v; rw [y,matchEq g e.ge] at t;exact nj t.symm
    · intro y; have t := invM g v; rw [y,matchEq g (show 20 ≤ D x j i by rw [Dsymm,e])] at t;exact ni t.symm
  have p (v : I) : f v + f (mate x v) ≤ 14*posScore x v := by
    rcases matchCases x v with ⟨r,z⟩|q
    · unfold posScore f; rw [r];have := soloRebate g v z;split <;> omega
    have y := smallFar g u v q
    have t : 0 ≤ posScore x v := le_max_left _ _
    unfold f; split_ifs with hv hw hn
    · omega
    · have := l v hv;omega
    · have z := l _ hn;rw [invM g] at z;omega
    omega
  have z := sum_le_sum (s:=univ) (fun v _ => p v)
  rw [pairSum g,← mul_sum] at z
  simp only [f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul] at z
  have := posTotal g;unfold T at *;omega

end A25.EvenCase