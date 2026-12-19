import LeapsInBounds.Proofs.A25.PinSix4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


def matched (x : Code 54) (i : I) := deg x 20 i+deg x 22 i
def loadBank (x : Code 54) (a : J) (u : ℤ) := ∑ i ∈ bank x a u, matched x i
noncomputable def pinLine (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  if i ∈ bank x a u then costPin x a u i + 2*matched x i - spare14 x a u i else min (deg x 14 i) 3
lemma sparePos (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ spare14 x a u i :=
  sum_nonneg fun j _ => by unfold credit14;split;exact le_rfl;exact eNonneg _ _ _ _
lemma markedPay (g : Good x) (e : 20 ≤ D x i j) :
    matched x i=1 ∧ (5 ≤ deg x 14 i+deg x 14 j ∨ 1 ≤ slackV x i) := by
  unfold matched;rcases farKind g e with h|h
  · have := slack20 g h;have := fiveTips20 g h;have := fivePrice g h;omega
  have := slack22 g h;have := fiveMarks g h;omega
lemma pinPair (g : Good x) (a : J) (u : ℤ) (i : I) :
    pinLine x a u i+pinLine x a u (mate x i) ≤ deg x 14 i+deg x 14 (mate x i)+4*slackV x i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have y := slackSolo z r;have := slackRow g i
    rw [r];unfold pinLine costPin matched;rw [r,ite_eq_left (rfl : i=i)];split <;> omega
  generalize h : mate x i=j at *
  have f : 20 ≤ D x j i := by rw [Dsymm];exact e
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  obtain ⟨di,b⟩ := markedPay g e
  have dj := (markedPay g f).1
  have := (slackRow g i).1;have := sparePos x a u i;have := sparePos x a u j
  have := deg_nn x 14 i;have := deg_nn x 14 j
  have := chipSum _ _ (deg_nn x 14 i) (deg_nn x 14 j)
  unfold pinLine costPin;rw [h,matchEq g f,di,dj,ite_eq_right n,ite_eq_right n.symm,(farTired g e).1,(farTired g f).1]
  by_cases hi : i ∈ bank x a u <;> by_cases hj : j ∈ bank x a u <;> simp only [hi,hj,ite_true,ite_false] <;> omega
lemma pinSum (g : Good x) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, costPin x a u i)+2*loadBank x a u+3*skipped x a u ≤ N x 14+2*Slack x := by
  have h := sum_le_sum (s:=univ) fun i _ => pinPair g a u i
  rw [pairSum g,sum_add_distrib,pairSum g,← mul_sum] at h
  change 2*(∑ i, pinLine x a u i) ≤ 2*N x 14+4*Slack x at h
  have y (j : I) (_ : j ∈ (bank x a u)ᶜ) : (∑ i ∈ bank x a u, credit14 x i j)+3*high14 x j ≤ min (deg x 14 j) 3 := by
    have t : (∑ i ∈ bank x a u, E x 14 i j) ≤ deg x 14 j := by
      rw [sum_congr rfl (fun i _ => Esymm x 14 i j)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
    by_cases z : 3 < deg x 14 j <;> simp only [credit14,high14,z,ite_true,ite_false,sum_const_zero] <;> omega
  have t := sum_le_sum y;rw [sum_add_distrib,sum_comm,← mul_sum] at t
  rw [← sum_add_sum_compl (bank x a u) (pinLine x a u)] at h
  have eq (v : I) (hv : v ∈ bank x a u) : pinLine x a u v=costPin x a u v+2*matched x v-spare14 x a u v := ite_eq_left hv
  have ne (v : I) (hv : v ∈ (bank x a u)ᶜ) : pinLine x a u v=min (deg x 14 v) 3 := ite_eq_right (mem_compl.mp hv)
  rw [sum_congr rfl eq,sum_congr rfl ne,sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  unfold spare14 at h;unfold loadBank skipped;omega

end A25.EvenCase