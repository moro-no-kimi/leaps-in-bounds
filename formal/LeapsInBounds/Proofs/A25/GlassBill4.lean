import LeapsInBounds.Proofs.A25.GlassPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma glassBlock (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (hi : i ∈ C) (h : blocked x a u i) : 4 ≤ ∑ j ∈ C, bluePay x a u j := by
  have y (v : I) (_ : v ∈ C) : blueFee x a u v ≤ bluePay x a u v := le_add_of_nonneg_left (offNN x a u v)
  have nn (v : I) (_ : v ∈ C) : 0 ≤ blueFee x a u v := (bluePos g a u v).2.2.2.1
  apply le_trans _ (sum_le_sum y)
  by_cases l : 20 ≤ D x i (mate x i) ∧ mate x i ∈ bank x a u
  · have n : i≠mate x i := by have e := l.1;intro t;rw [← t,Dself] at e;omega
    have m : mate x i ∈ C := by
      by_contra z;have v := shardWall g hu p l.2 z hi
      rw [gap,ite_eq_right n.symm,Dsymm] at v;omega
    have t := sum_le_sum_of_subset_of_nonneg (f:=blueFee x a u) (show ({i,mate x i} : Finset I) ⊆ C by simp [insert_subset_iff,hi,m]) (fun j hj _ => nn j hj)
    rw [sum_pair n] at t;have r := (bluePos g a u (mate x i)).1
    rw [(farTired g (show 20 ≤ D x (mate x i) i by rw [Dsymm];exact l.1)).2] at r
    rw [show blueFee x a u i=2 by rw [blueFee,ite_eq_left l]] at t;omega
  have v := single_le_sum nn hi
  have := blindCap g (blindTip (p.sub hi) h)
  rw [blueFee,ite_eq_right l,tired,ite_eq_right (by omega : deg x 18 i ≠5)] at v;omega
lemma glassSix (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (p : shard x a u C w) (b : C.card=6) :
    10 ≤ (∑ i ∈ C, sixPay x a u i)+5*(∑ i ∈ C, shut x a u i) := by
  have := sum_nonneg (s:=C) fun i _ => shutNN x a u i
  rcases doubleHeavy g hu p b with ⟨f,r,l⟩|⟨i,hi,j,hj,ne,s,t⟩
  · have := (localSix g hu r l b m).1;omega
  have o := sum_le_sum_of_subset_of_nonneg (f:=shut x a u) (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,hi,hj])
    (fun k _ _ => shutNN x a u k)
  rw [sum_pair ne,shutOne (blockedHeavy g hu p hi s),shutOne (blockedHeavy g hu p hj t)] at o
  have := sum_nonneg (s:=C) fun i _ => sixNN x a u i;omega
lemma glassBill (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (p : shard x a u C w)
    (b : C.card=6 ∨ C.card=8) : 3*(C.card:ℤ) ≤ 8+∑ i ∈ C, (bluePay x a u i+12*shut x a u i) := by
  rw [sum_add_distrib,← mul_sum]
  have := sum_nonneg (s:=C) fun i _ => shutNN x a u i
  rcases b with c|c
  · have := glassSix g hu m p c;have := sum_le_sum (s:=C) fun i _ => (bluePos g a u i).2.1;omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · have := glassEight g hu p l c;omega
  push Not at l;obtain ⟨v,hv,y⟩ := l
  have d := blockedHeavy g hu p hv y
  have t := single_le_sum (f:=shut x a u) (fun j _ => shutNN x a u j) hv;rw [shutOne d] at t
  have := glassBlock g hu p hv d;omega

end A25.EvenCase
