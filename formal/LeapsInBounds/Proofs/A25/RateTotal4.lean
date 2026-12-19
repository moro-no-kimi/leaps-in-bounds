import LeapsInBounds.Proofs.A25.PairRate4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


theorem jointRate (g : Good x) :
    7*(∑ i, burden x i)+20*(270-N x 18) ≤ 100*S x ∧
    (∑ i, burden x i)+32*(270-N x 18) ≤ 72*S x+2*A x+648 := by
  have y := sum_le_sum (s:=univ) (fun i _ => (pairRate g i).1)
  have z := sum_le_sum (s:=univ) (fun i _ => (pairRate g i).2)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,pairSum g,pairSum g,pairSum g] at y
  rw [sum_add_distrib,pairSum g,← mul_sum,pairSum g,sum_add_distrib,← mul_sum,pairSum g,← mul_sum,sum_add_distrib,
    pairSum g,massH] at z
  simp only [deficit,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at y z
  unfold S N;unfold I at *;omega
lemma lowBurden (_g : Good x) (e : D x i j=20) :
    (-12*(deg x 18 i+deg x 18 j)-6*(deg x 16 i+deg x 16 j)-
      2*(∑ v ∈ both x i j 18, H x v)-(∑ v ∈ both x i j 16, H x v)) ≤ ∑ v, burden x v := by
  let F := both x i j 18; let C := both x i j 16
  have dis : Disjoint F C := by
    apply disjoint_left.mpr;intro v h l;have := inBoth.mp h;have := inBoth.mp l;have := perimeter x i j v;omega
  have t := sum_le_sum_of_subset_of_nonneg (f:=burden x) (subset_univ (F ∪ C))
    (fun v _ _ => by unfold burden;split <;> omega)
  rw [sum_union dis] at t
  have y (v : I) (hv : v ∈ F) : -12-2*H x v ≤ burden x v := by
    have r : 1 ≤ deg x 18 v := by
      rcases inBoth.mp hv with h|h
      · have l := degHere x v i;rw [Dsymm,h] at l;exact l
      have l := degHere x v j;rw [Dsymm,h] at l;exact l
    unfold burden;split <;> omega
  have z (v : I) (_ : v ∈ C) : -6-H x v ≤ burden x v := by unfold burden;split <;> omega
  have a := sum_le_sum y;have b := sum_le_sum z
  unfold F C at *
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,cardBoth x i j e.ge 18 (by decide),
    cardBoth x i j e.ge 16 (by decide)] at a b
  linarith only [t,a,b]

lemma burdenGrid (g : Good x) : 0 ≤ (∑ i, burden x i) ∧ (∑ i, burden x i)%4=0 := by
  constructor
  · apply sum_nonneg;intro v _;unfold burden;split <;> omega
  apply Int.emod_eq_zero_of_dvd
  apply dvd_sum;intro i _;have := rowH g i;unfold burden;split <;> omega

end A25.EvenCase