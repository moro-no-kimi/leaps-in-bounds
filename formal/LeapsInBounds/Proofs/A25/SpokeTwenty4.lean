import LeapsInBounds.Proofs.A25.CrossLong4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma spokeTwenty (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F)
    (b : (bank x a u).card ≤ 28) : 20 ≤ N x 14 := by
  have y (v : I) (hv : v ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ F, (E x 18 v j+E x 14 v j) := by
    have h := mem_compl.mp hv
    have t := spokeLine g hu p v
    rw [ite_eq_right (show v≠i by rintro rfl;exact h p.here),ite_eq_right (show v∉F from fun z => h (p.side z)),ite_eq_right h] at t
    exact oddToken g F v _ t (gapNN g v i)
  have l := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at l
  have r (j : I) (hj : j ∈ F) : (∑ v ∈ (bank x a u)ᶜ, (E x 18 v j+E x 14 v j)) ≤ 4+exit14 x a u j := by
    have t (k : ℤ) : (∑ v ∈ bank x a u, E x k j v)+(∑ v ∈ (bank x a u)ᶜ, E x k j v)=deg x k j := sum_add_sum_compl _ _
    have h := single_le_sum (f:=E x 18 j) (fun v _ => eNonneg x 18 j v) p.here
    rw [Esymm x 18 j i,E,ite_eq_left (spokeTip g hu p j hj)] at h
    rw [sum_congr rfl (fun v _ => by rw [Esymm x 18 v j,Esymm x 14 v j]),sum_add_distrib]
    have := sum_nonneg (s:=bank x a u) fun v _ => eNonneg x 14 j v
    have c := t 14;have d := t 18;have w := cap18 g j;unfold exit14;linarith! only [h,d,w]
  have o := l.trans (sum_le_sum r);rw [sum_add_distrib,sum_const,nsmul_eq_mul,p.m] at o
  have t (j : I) (_ : j ∈ F) : 2*exit14 x a u j ≤ offCost x a u j := by
    unfold offCost;have := (exitPos x a u j).2;omega
  have e := (sum_le_sum t).trans ((sum_le_sum_of_subset_of_nonneg p.side (fun v _ _ => offNN x a u v)).trans (offBound x a u))
  rw [← mul_sum] at e;omega

def blocked (x : Code 54) (a : J) (u : ℤ) (i : I) := ∀ j ∉ bank x a u, D x i j < 18
lemma blockedHeavy (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (_hi : i ∈ C) (h : ∑ j, w j < 6*w i) : blocked x a u i := by
  have t (j : I) (e : j ∉ bank x a u) : D x i j < 18 := by
    by_contra! z
    have l := single_le_sum (f:=fun v => w v*gap x j v) (fun v _ => mul_nonneg (p.nn _) (gapNN g j v)) (mem_univ i)
    have q := shardOuter g hu p e
    have r : 3 ≤ gap x j i := by
      have n : j≠i := by intro y;subst j;rw [Dself] at z;omega
      rw [gapRev];unfold gap;rw [ite_eq_right n.symm];omega
    have := mul_le_mul_of_nonneg_left r (p.nn i);omega
  exact t

lemma blockedFour (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=4) :
    ∀ i ∈ C, blocked x a u i := by
  intro i hi
  unfold blocked
  exact by
    intro j hj
    have n : j≠i := by rintro rfl;exact hj (p.sub hi)
    have r := single_le_sum (f:=gap x j) (fun k _ => gapNN g j k) hi
    rw [fourLine g hu p m,ite_eq_right (show j∉C from fun z => hj (p.sub z)),ite_eq_right hj,gap,ite_eq_right n] at r
    rw [Dsymm];omega

lemma localSix (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j)
    (m : C.card=6) (b : (bank x a u).card=28) :
    10 ≤ ∑ i ∈ C, sixPay x a u i ∧
    10+(∑ i ∈ C, if deg x 18 i ≤ 3 then (1:ℤ) else 0) ≤ ∑ i ∈ C, sixPay x a u i := by
  have h := sum_le_sum (s:=C) fun i hi => midSixRow g (p.sub hi) (capInner g hu p l m hi)
  have y : 26 ≤ ∑ i ∈ C, outTokens x a u i := by
    have t := capToken g hu p l m;rw [b] at t;norm_num at t;exact t
  have t := sum_nonneg (s:=C) fun i _ => show (0:ℤ) ≤ (if deg x 18 i ≤ 3 then (1:ℤ) else 0) by split <;> decide
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,m] at h
  unfold sixPay;rw [sum_add_distrib];omega


end A25.EvenCase