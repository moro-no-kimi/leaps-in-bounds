import LeapsInBounds.Proofs.A25.Duo4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma duoHigh (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5)
    (c : deg x 16 i+deg x 16 j=3) :
    4*(6*(H x i+H x j)+2*(∑ v ∈ both x i j 18, H x v)+(∑ v ∈ both x i j 16, H x v)) ≤
      A x+4*parityCount x-4*(H x i+H x j)+96 := by
  let S := both x i j 18; let T := both x i j 16
  have a : (S.card:ℤ)=5 := (cardBoth x i j e.ge _ (by decide)).trans d
  have b : (T.card:ℤ)=3 := (cardBoth x i j e.ge _ (by decide)).trans c
  have dis : Disjoint S T := by
    apply disjoint_left.mpr; intro v hv hv'
    have := inBoth.mp hv; have := inBoth.mp hv'; have := perimeter x i j v; omega
  let L (z : J) := 6*U x i j z + 2*vec x S z + vec x T z
  have id (z : J) : L z ^ 2 = 36*U x i j z ^ 2 + 4*vec x S z ^ 2 + vec x T z ^ 2 +
      24*(U x i j z * vec x S z) + 12*(U x i j z * vec x T z) + 4*(vec x S z * vec x T z) := by unfold L; ring
  have us := Uvec g e.ge (r:=18) (by decide) (Subset.refl S)
  have ut := Uvec g e.ge (r:=16) (by decide) (Subset.refl T)
  have bs := vecBound g S; have bt := vecBound g T; have st := crossBound g _ _ dis
  rw [a] at us bs st; rw [b] at ut bt st
  have norm : ∑ z, L z ^ 2 ≤ 25 := by
    simp only [id,sum_add_distrib,← mul_sum,U2,e]; linarith only [us,ut,bs,bt,st]
  have odd (z : J) (_ : z ∈ univ) : 1 ≤ L z^2 := by
    apply sq_ge_one_of_odd;have := vecParity x T z;unfold L;omega
  have l (z : J) : L z^2 ≤ 1 := by
    have t := single_le_sum (s:=univ) (f:=fun u => L u^2-1) (fun u hu => sub_nonneg.mpr (odd u hu)) (mem_univ z)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t;omega
  have w : (∑ z, U x i j z*L z) ≤ 2 := by
    simp only [L,mul_add,mul_left_comm (U x i j _) (6:ℤ),mul_left_comm (U x i j _) (2:ℤ),← sq,
      sum_add_distrib,← mul_sum,U2,e];linarith only [us,ut]
  have y (R : Finset I) : ∑ z, vec x R z*s x z=∑ v ∈ R, H x v := by unfold H vec;rw [sum_comm];simp only [sum_mul]
  have u : (∑ z, L z*s x z)=6*(H x i+H x j)+2*(∑ v ∈ S, H x v)+(∑ v ∈ T, H x v) := by
    simp only [L,add_mul,mul_assoc,sum_add_distrib,← mul_sum,y];simp only [U,H,add_mul,sum_add_distrib]
  have p := offsetSign x i j e L l;rw [u] at p;unfold S T at *;omega

theorem atMost32 (g : Good x) (e : D x i j=20) (d : 5 ≤ deg x 18 i+deg x 18 j)
    (hot : score x i + score x j ≤ 1) : H x i+H x j ≤ 32 := by
  have a := (isoInfo g e.ge).1 e;have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e])).1 (by rw [Dsymm,e])
  have l := limitTwenty g e d
  by_contra! bad;have h : H x i+H x j=36 := by omega
  have := supportPay g e.ge;have := normCapS g;have y := duoLow g e
  have m := edge20 g e;have := deg_nn x 16 i;have := deg_nn x 16 j;have := deg_nn x 14 i;have := deg_nn x 14 j
  by_cases u : deg x 18 i+deg x 18 j=5
  · have c : deg x 16 i+deg x 16 j=3 := by have := sharp20 g e u;omega
    have := duoHigh g e u c;omega
  have r : both x i j 16=∅ := card_eq_zero.mp (by have := cardBoth x i j e.ge 16 (by decide);omega)
  rw [r,sum_empty] at y;have := pairedStarBound g e d;omega

theorem positiveFar (g : Good x) (e : 20 ≤ D x i j) : 1 ≤ score x i+score x j := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := isoInfo g e; have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e)
  rw [Dsymm x j i] at b
  have := deg_nn x 14 i;have := deg_nn x 14 j
  rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with y|y|y
  · have := a.1 y;have := b.1 y;have := atMost32 g y;have := sharp20 g y;have := edge20 g y;omega
  · have := a.2.1 y;have := b.2.1 y;have := cost22 g y;omega
  have t := pairProjection x i j 6;rw [y] at t;have := (debtLower g).2.1;have := a.2.2 y;have := b.2.2 y;omega

end A25.EvenCase