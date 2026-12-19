import LeapsInBounds.Proofs.A25.NetLight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma zeroKind (g : Good x) (q : Slack x=0) (e : 20 ≤ D x i j) : D x i j=22 := by
  rcases farKind g e with h|h
  · have t := single_le_sum (s:=univ) (f:=deg x 20) (fun v _ => deg_nn x 20 v) (mem_univ i)
    change deg x 20 i ≤ N x 20 at t;have := (zeroShape g q).2.1;have := slack20 g h;omega
  exact h
lemma zeroSolo (g : Good x) (q : Slack x=0) (r : mate x i=i) (z : ∀ j, D x i j < 20) :
    deficit x i=0 := by
  have := slackSolo z r;have := slackLe g i;have := defPos4 g i;omega
lemma zeroCover (g : Good x) (q : Slack x=0) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) :
    (∃ i j, D x i j=22 ∧ i ∈ bank x a u ∧ j ∈ bank x a u) ∨
    (parityCount x=9 ∧ ∀ i j, D x i j=22 → x i a=x j a) := by
  by_cases l : lightBank x a u
  · have := zeroShape g q;have := (scoreFloor g).1;have := (slackCap g).1
    have := budget32 g
    have nb : N x 14 < 30 ∨ N x 14=30 := by
      rcases (zeroShape g q).2.2.2.2 with e|e <;> rw [e] at this <;> norm_num at this <;> omega
    have nz (i j : I) (e : D x i j=22) : x i a=x j a := by
      by_contra n;have := splitCross g (show 20 ≤ D x i j by omega) hu m l n;have := fiveMarks g e;omega
    have v := cornerLight g hu m l;have k := budget32 g
    have k9 : parityCount x=9 := by
      by_contra! no;rw [show parityCount x=7 by omega] at k;norm_num at k;omega
    right;refine ⟨k9,nz⟩
  left
  unfold lightBank at l;push Not at l;obtain ⟨i,hi,t⟩ := l
  rcases matchCases x i with ⟨r,z⟩|e
  · have := zeroSolo g q r z;unfold deficit at this;have := blindCap g (blindTip hi t);omega
  exact ⟨i,_,zeroKind g q e,hi,by by_contra v;have := t _ v;omega⟩
lemma zeroHit (g : Good x) (q : Slack x=0) (a : J) : 2*ev x a ≤ ∑ i, shield x i a := by
  rcases classVal x a with z|z
  · rw [z,mul_zero];exact sum_nonneg fun i _ => shieldNN x i a
  obtain ⟨u,h,m,_⟩ := midActive g a z;rw [z,mul_one]
  rcases zeroCover g q h m with ⟨i,j,e,r,t⟩|⟨_,t⟩
  · exact shieldLong g e (sameSide r t)
  obtain ⟨i,j,e⟩ := hasD x 22 (by have := zeroShape g q;omega)
  exact shieldLong g e (t i j e)
lemma zeroMajor (g : Good x) (q : Slack x=0) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) :
    ∃ i j, D x i j=22 ∧ i ∈ bank x a u ∧ j ∈ bank x a u := by
  rcases zeroCover g q hu m with h|⟨k,t⟩
  · exact h
  have l := sum_le_sum (s:=univ) fun i _ => shieldRow g (show Slack x ≤ 2 by omega) i
  rw [sum_add_distrib,← mul_sum,sum_comm] at l
  change (∑ b, ∑ i, shield x i b) ≤ Slack x+3*N x 22 at l
  have le (c : J) (_ : c∈univ) := zeroHit g q c
  have y := (sum_eq_sum_iff_of_le le).mp (by apply le_antisymm (sum_le_sum le);rw [← mul_sum];unfold parityCount at k;have := zeroShape g q;omega) a (mem_univ _)
  have v (i : I) (_ : i ∈ univ) : deg x 22 i ≤ shield x i a := by
    rcases matchCases x i with ⟨r,z⟩|e
    · rw [(slackSolo z r).2.2];exact shieldNN x i a
    have f := zeroKind g q e;have ne : mate x i ≠ i := by intro b;rw [b,Dself] at f;omega
    rw [(slack22 g f).2.2,shield,ite_eq_right ne,ite_eq_left f,Z,ite_eq_left (t _ _ f)]
  have p := sum_le_sum v;change N x 22 ≤ ∑ i, shield x i a at p
  have := classVal x a;have := zeroShape g q;omega

end A25.EvenCase
