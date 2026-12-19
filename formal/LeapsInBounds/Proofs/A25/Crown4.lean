import LeapsInBounds.Proofs.A25.SelectCone4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

noncomputable def crown (x : Code 54) (i : I) : ℤ :=
  if D x i (mate x i)=20 ∧ deg x 18 i+deg x 18 (mate x i)=5 then 1 else 0
noncomputable def circ (x : Code 54) : ℤ := ∑ i, crown x i
lemma crown01 (x : Code 54) (i : I) : crown x i=0 ∨ crown x i=1 := by unfold crown;split <;> omega
lemma crownM (g : Good x) (i : I) : crown x (mate x i)=crown x i := by
  unfold crown;rw [invM g,Dsymm x (mate x i) i,add_comm]
lemma crownFit (g : Good x) (i : I) :
    deg x 20 i-slackV x i ≤ crown x i ∧ crown x i ≤ deg x 20 i := by
  have := (slackRow g i).1
  unfold crown
  rcases matchCases x i with ⟨m,z⟩|e
  · have := slackSolo z m;have := z (mate x i);split <;> omega
  rcases farKind g e with v|v
  · have := slack20 g v;split <;> omega
  have := slack22 g v;split <;> omega
lemma circFit (g : Good x) : N x 20-Slack x ≤ circ x ∧ circ x ≤ N x 20 := by
  have h := sum_le_sum (s:=univ) fun i _ => (crownFit g i).1
  rw [sum_sub_distrib] at h;exact ⟨h,sum_le_sum fun i _ => (crownFit g i).2⟩
lemma circEven (g : Good x) : circ x % 2=0 := by
  let f (i : I) := if i < mate x i then crown x i else 0
  have e (i : I) : f i+f (mate x i)=crown x i := by
    unfold f;rw [invM g,crownM g]
    rcases lt_trichotomy i (mate x i) with h|h|h
    · simp [h,not_lt.mpr h.le]
    · simp [← h,crown,Dself]
    simp [h,not_lt.mpr h.le]
  have t := pairSum g f;simp only [e] at t;unfold circ;rw [t];omega
lemma crownGap (g : Good x) (i : I) :
    crown x i*gap x i (mate x i)*crown x (mate x i)=4*crown x i := by
  rw [crownM g];unfold crown;split
  · rename_i h;have n : i≠mate x i := by have e := h.1;intro v;rw [← v,Dself] at e;omega
    rw [gap,ite_eq_right n,h.1];decide
  simp
lemma crownRow (g : Good x) (i : I) :
    20*(crown x i+crown x (mate x i)) ≤
    (crown x i*H x i+crown x (mate x i)*H x (mate x i))+
    4*(crown x i*deg x 14 i+crown x (mate x i)*deg x 14 (mate x i)) := by
  rw [crownM g];unfold crown;split
  · rename_i h;obtain ⟨e,d⟩ := h;have u : D x (mate x i) i=20 := by rw [Dsymm,e]
    have := ((isoInfo g e.ge).1 e).2;have := ((isoInfo g u.ge).1 u).2
    have := sharp20 g e d;omega
  simp

end A25.EvenCase
