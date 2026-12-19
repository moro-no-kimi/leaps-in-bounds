import LeapsInBounds.Proofs.A25.RateTotal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma unitFar (g : Good x) (e : 20 ≤ D x i j) (h : score x i+score x j=1) :
    D x i j=20 ∧ H x i+H x j=32 ∧ 5 ≤ deg x 18 i+deg x 18 j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := isoInfo g e; have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e)
  rw [Dsymm x j i] at b
  have := deg_nn x 14 i;have := deg_nn x 14 j
  rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with y|y|y
  · have := a.1 y;have := b.1 y;have := atMost32 g y;have := sharp20 g y;have := edge20 g y;omega
  · have := a.2.1 y;have := b.2.1 y;have := cost22 g y;omega
  have t := pairProjection x i j 6;rw [y] at t;have := (debtLower g).2.1;have := a.2.2 y;have := b.2.2 y;omega


lemma unitLimits (g : Good x) (e : 20 ≤ D x i j) (h : score x i+score x j=1) :
    6 ≤ S x ∧ S x ≤ 14 ∧ 232 ≤ N x 18 ∧ 270-N x 18 ≤ 3*S x-2 := by
  obtain ⟨u,r,d⟩ := unitFar g e h
  have := supportPay g e;have := normCapS g;have := burdenTotal g;have := (jointRate g).1
  have := burdenGrid g;have := (parity54 g).2;have := countEven x 18 (by decide)
  have a := (isoInfo g e).1 u;have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,u])).1 (by rw [Dsymm,u])
  have y := lowBurden g u;have m := edge20 g u
  by_cases z : deg x 18 i+deg x 18 j=5
  · have c : deg x 16 i+deg x 16 j=3 := by omega
    have := duoHigh g u z c;omega
  have t : both x i j 16=∅ := card_eq_zero.mp (by have := cardBoth x i j e 16 (by decide);omega)
  rw [t,sum_empty] at y;have := pairedStarBound g u d;omega

theorem straightRate (g : Good x) : 270-N x 18 ≤ 3*S x := by
  by_cases y : ∃ i j, 20 ≤ D x i j ∧ score x i+score x j=1
  · obtain ⟨i,j,e,h⟩ := y;have := unitLimits g e h;omega
  have rate (i : I) : deficit x i+deficit x (mate x i) ≤ 3*(score x i+score x (mate x i)) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · rw [r,solo x z];have := cap18 g i;have := deg_nn x 14 i;unfold deficit;omega
    generalize hx : mate x i=j at *
    have p : 2 ≤ score x i+score x j := by
      have := positiveFar g e;have q : score x i+score x j≠1 := fun h => y ⟨i,j,e,h⟩;omega
    have n : i≠j := by rintro rfl;rw [Dself] at e;omega
    have a := isoInfo g e;have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e);rw [Dsymm x j i] at b
    have := deg_nn x 14 i;have := deg_nn x 14 j;unfold deficit
    rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with u|u|u
    · have := a.1 u;have := b.1 u;omega
    · have := a.2.1 u;have := b.2.1 u;have := cost22 g u;omega
    have t := pairProjection x i j 6;rw [u] at t;have := (debtLower g).2.1;have := a.2.2 u;have := b.2.2 u;omega
  have l := sum_le_sum (s:=univ) (fun i _ => rate i)
  rw [← mul_sum,pairSum g,pairSum g] at l
  simp only [deficit,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at l
  unfold N S;unfold I at *;omega

theorem rate176 (g : Good x) : 176 ≤ N x 18 ∧ (N x 18 < 180 → S x=32 ∧ A x=44 ∧ B x=584) := by
  have y := scoreFloor g;have := countEven x 18 (by decide);have := (parity54 g).2
  have := straightRate g;have := (jointRate g).2;have := (burdenGrid g).1;omega

end A25.EvenCase
