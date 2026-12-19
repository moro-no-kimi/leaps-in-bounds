import LeapsInBounds.Proofs.A25.SpokeExtra4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


noncomputable def zen (x : Code 54) (i : I) : ℤ :=
  if D x i (mate x i)=20 ∧ deg x 18 i=0 then 1 else 0
noncomputable def tollRay (x : Code 54) : ℤ := if N x 14+parityCount x < 35 then 2 else 1
noncomputable def ray (x : Code 54) (i : I) (a : J) : ℤ :=
  if mate x i=i ∧ tollRay x ≤ deficit x i then blind x i a else 0
noncomputable def rays (x : Code 54) (i : I) : ℤ := ∑ a, ray x i a
lemma rayNN (x : Code 54) (i : I) (a : J) : 0 ≤ ray x i a := by
  unfold ray;split;exact blindNN _ _ _;exact le_rfl
lemma zenNN (x : Code 54) (i : I) : 0 ≤ zen x i := by unfold zen;split <;> decide
lemma rayCost (g : Good x) (s : Slack x ≤ 6) (i : I) :
    2*tollRay x*rays x i+2*(zen x i+zen x (mate x i)) ≤ slackV x i := by
  rcases matchCases x i with ⟨m,z⟩|e
  · have t := (slackSolo z m).1;have := slackLe g i
    have d : 2 ≤ deg x 18 i := by unfold deficit at t;omega
    simp only [rays,ray,zen,m,Dself,show ¬ (0:ℤ)=20 by decide,false_and,ite_false,true_and]
    by_cases y : tollRay x ≤ deficit x i
    · simp only [ite_eq_left y];have := blindOne g d;unfold tollRay at *;split_ifs at * <;> omega
    simp only [ite_eq_right y,sum_const_zero];have := (slackRow g i).1;omega
  have ne : mate x i≠i := by intro z;rw [z,Dself] at e;omega
  simp only [rays,ray,ne,false_and,ite_false,sum_const_zero,mul_zero,zero_add,zen,invM g,Dsymm x (mate x i) i]
  rcases farKind g e with h|h
  · have := (slack20 g h).1;have := fiveTips20 g h
    have := (biasedFar g h).1;have := (biasedFar g (i:=mate x i) (j:=i) (by rw [Dsymm,h])).1
    simp only [h,true_and];split_ifs <;> omega
  simp only [h,show ¬ (22:ℤ)=20 by decide,false_and,ite_false];have := (slackRow g i).1;omega
lemma rayTotal (g : Good x) (s : Slack x ≤ 6) :
    2*tollRay x*(∑ v, rays x v)+4*(∑ v, zen x v) ≤ Slack x := by
  have y := sum_le_sum (s:=univ) fun v _ => rayCost g s v
  rw [sum_add_distrib,← mul_sum,← mul_sum,pairSum g] at y
  change 2*tollRay x*(∑ v, rays x v)+2*(2*∑ v, zen x v) ≤ Slack x at y;omega

lemma zenBound (g : Good x) (s : Slack x ≤ 6) :
    (∑ v, rays x v)+5*(∑ v, zen x v) ≤ 6 ∧
    (N x 14+parityCount x < 35 → (∑ v, rays x v)+5*(∑ v, zen x v) ≤ 5) := by
  have y := rayTotal g s;have := sum_nonneg (s:=univ) fun v _ => sum_nonneg (s:=univ) fun a _ => rayNN x v a
  change 0 ≤ ∑ v, rays x v at this
  unfold tollRay at y;split at y <;> omega

end A25.EvenCase