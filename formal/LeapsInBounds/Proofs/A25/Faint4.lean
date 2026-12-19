import LeapsInBounds.Proofs.A25.PairChoice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

/-- Twice unpaired deficit, or the paired deficit beyond the minimum. -/
noncomputable def slackV (x : Code 54) (i : I) : ℤ :=
  deficit x i+deficit x (mate x i)-5*deg x 20 i-10*deg x 22 i
noncomputable def Slack (x : Code 54) : ℤ := ∑ v, slackV x v
lemma slackTotal (g : Good x) : Slack x=2*(270-N x 18)-5*N x 20-10*N x 22 := by
  unfold Slack slackV;rw [sum_sub_distrib,sum_sub_distrib,pairSum g,deficitSum4,← mul_sum,← mul_sum];rfl
lemma slackSolo (z : ∀ v, D x i v<20) (m : mate x i=i) :
    slackV x i=2*deficit x i ∧ deg x 20 i=0 ∧ deg x 22 i=0 := by
  have zero (d : ℤ) (p : 20 ≤ d) : deg x d i=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := z j;split <;> omega
  unfold slackV;rw [m,zero 20 (by decide),zero 22 (by decide)];omega
lemma slack20 (g : Good x) (e : D x i j=20) :
    slackV x i=5-(deg x 18 i+deg x 18 j) ∧ deg x 20 i=1 ∧ deg x 22 i=0 := by
  have t := (farIso g e.ge).1;have y := degHere x i j;rw [e] at y
  have := deg_nn x 22 i;have := deg_nn x 24 i
  unfold slackV deficit;rw [matchEq g e.ge];omega
lemma slack22 (g : Good x) (e : D x i j=22) :
    slackV x i=0 ∧ deg x 20 i=0 ∧ deg x 22 i=1 := by
  have t := farIso g (show 20 ≤ D x i j by omega)
  have u := farIso g (i:=j) (j:=i) (by rw [Dsymm,e];decide)
  have := t.2.1 e.ge;have := u.2.1 (by rw [Dsymm,e])
  have y := degHere x i j;rw [e] at y
  have := deg_nn x 20 i;have := deg_nn x 24 i
  unfold slackV deficit;rw [matchEq g (show 20 ≤ D x i j by omega)];omega
lemma farKind (g : Good x) (e : 20 ≤ D x i j) : D x i j=20 ∨ D x i j=22 := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have := lengths g i j n;have := noLast g i j;omega
lemma slackRow (g : Good x) (i : I) :
    0 ≤ slackV x i ∧ 2*residualD x i ≤ slackV x i ∧
    2*tired x i ≤ slackV x i+2*deg x 20 i+2*deg x 22 i := by
  rcases matchCases x i with ⟨m,z⟩|e
  · have := slackSolo z m;have := cap18 g i;unfold deficit at *;unfold residualD tired;split_ifs <;> omega
  have := farTired g e
  rcases farKind g e with y|y
  · have := slack20 g y;have := fiveTips20 g y;omega
  have := slack22 g y;omega
lemma slackLe (g : Good x) (i : I) : slackV x i ≤ Slack x :=
  single_le_sum (f:=slackV x) (fun v _ => (slackRow g v).1) (mem_univ i)
lemma slackCap (g : Good x) :
    2*(∑ v, residualD x v) ≤ Slack x ∧ 2*(∑ v, tired x v) ≤ Slack x+2*N x 20+2*N x 22 := by
  have r := sum_le_sum (s:=univ) fun v _ => (slackRow g v).2.1
  have t := sum_le_sum (s:=univ) fun v _ => (slackRow g v).2.2
  rw [← mul_sum] at r;rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at t
  exact ⟨r,t⟩
lemma slackPair (g : Good x) (e : D x i j=20) : 2*(5-(deg x 18 i+deg x 18 j)) ≤ Slack x := by
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have y := sum_le_sum_of_subset_of_nonneg (f:=slackV x) (subset_univ {i,j}) (fun v _ _ => (slackRow g v).1)
  rw [sum_pair ne,(slack20 g e).1,(slack20 g (i:=j) (j:=i) (by rw [Dsymm,e])).1] at y;unfold Slack;omega

end A25.EvenCase
