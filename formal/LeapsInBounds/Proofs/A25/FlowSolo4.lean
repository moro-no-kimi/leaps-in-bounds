import LeapsInBounds.Proofs.A25.FlowSite4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma flowTotal (g : Good x) (q : Slack x=0) : (∑ a, ∑ i, shield x i a) ≤ 18 := by
  have l := sum_le_sum (s:=univ) fun i _ => shieldRow g (show Slack x ≤ 2 by omega) i
  rw [sum_add_distrib,← mul_sum,sum_comm] at l
  change (∑ b, ∑ i, shield x i b) ≤ Slack x+3*N x 22 at l
  have := zeroShape g q;omega
lemma flowTight (g : Good x) (q : Slack x=0) (h : parityCount x=9) (a : J) :
    vec x (marked22 x) a=s x a := by
  have le (c : J) (_ : c∈univ) := zeroHit g q c
  have y := (sum_eq_sum_iff_of_le le).mp (by
    apply le_antisymm (sum_le_sum le);rw [← mul_sum];unfold parityCount at h;have := flowTotal g q;omega) a (mem_univ _)
  unfold vec;rw [markSum g];have := flowSite g q a (.inl rfl : (1:ℤ)=1 ∨ (1:ℤ)= -1)
  have := flowSite g q a (.inr rfl : (-1:ℤ)=1 ∨ (-1:ℤ)= -1);omega
lemma zeroSeven (g : Good x) (q : Slack x=0) : parityCount x=7 := by
  have z := zeroShape g q;by_contra h
  have b := sixIncidence g (marked22 x) (by rw [markSize g,z.2.2.1]) (flowTight g q (by omega))
  have y : (∑ v ∈ marked22 x, deg x 18 v)=0 := by
    apply sum_eq_zero;intro i t;have r := (mem_filter.mp t).2
    rcases matchCases x i with ⟨p,l⟩|e
    · have := slackSolo l p;omega
    exact ((isoInfo g e).2.1 (zeroKind g q e)).2
  rw [y] at b;omega
lemma flowSolo (g : Good x) (q : Slack x=0) (z : ∀ j, D x i j < 20) : seats x i ≤ 6 := by
  have v := sum_le_sum (s:=univ) fun a _ => flowSite g q a (Xpm x i a)
  simp only [sum_add_distrib,← mul_sum,← markSum g] at v
  change 2*parityCount x+H x i ≤ (∑ a, ∑ j, shield x j a)+∑ a, X x i a*vec x (marked22 x) a at v
  rw [rowVec] at v
  have l (j : I) (p : j ∈ marked22 x) : dot x i j ≤ 1 := by
    apply dotMax g;intro e;subst j;have r := (mem_filter.mp p).2
    rcases matchCases x i with ⟨m,_⟩|e
    · have := slackSolo z m;omega
    have := z (mate x i);omega
  have y := sum_le_sum l;rw [sum_const,nsmul_eq_mul,markSize g] at y
  change (∑ j ∈ marked22 x, dot x i j) ≤ N x 22*1 at y
  have := seatsEq g i;have := flowTotal g q;have := zeroSeven g q;have := zeroShape g q;omega

end A25.EvenCase