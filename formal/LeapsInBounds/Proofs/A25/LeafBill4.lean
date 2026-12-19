import LeapsInBounds.Proofs.A25.LeafGap4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

def reserve (x : Code 54) (a : J) (u : ℤ) (i : I) := ticketBill x a u i+deficit x i-8*leaf x i
lemma reserveNN (g : Good x) (a : J) (u : ℤ) (i : I) : 0 ≤ reserve x a u i := by
  have := leafCap g i;have := deg_nn x 14 i;have := (exitPos x a u i).1
  unfold reserve ticketBill;unfold exit14 at *;omega
lemma leafTicket (g : Good x) (short : ∀ i j, D x i j<20) (hi : i ∈ bank x a u)
    (q : ∑ j ∈ bank x a u, gap x i j=6) :
    2*(∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j)) ≤ 7+reserve x a u i := by
  have r := (ticket g short hi q).2
  have t := (exitPos x a u i).2;unfold exit14 at t
  have l : (∑ j ∈ (bank x a u)ᶜ, E x 18 i j) ≤ deg x 18 i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
  unfold reserve leaf ticketBill;split
  · rw [sum_add_distrib];unfold deficit;omega
  have := defPos4 g i;omega
lemma leafLine (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) (h : leaves x C ≤ 1) (m : C.card=6) (j : I) :
    ∑ i ∈ C, gap x j i=if j ∈ C then 6 else if j ∈ bank x a u then 0 else 3 := by
  have y := (leafBalanced g short hu p l h).2 m
  have e := rowVec x j C
  have v : vec x C a=6*u := by
    unfold vec;rw [sum_congr rfl (fun i hi => onBank.mp (p.sub hi)),sum_const,nsmul_eq_mul,m];norm_num
  rw [sum_eq_single a,v] at e
  · simp only [gapLine g,diagU,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,sum_const,nsmul_eq_mul,m] at e
    by_cases hj : j ∈ C
    · rw [onBank.mp (p.sub hj),ite_eq_left hj] at e;rw [ite_eq_left hj]
      rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
    rw [ite_eq_right hj] at e ⊢;split
    · rename_i t;rw [onBank.mp t] at e;rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
    rename_i t;have d : X x j a= -u := by have := Xpm x j a;rw [onBank] at t;omega
    rw [d] at e;rcases hu with rfl|rfl <;> norm_num at e <;> linarith only [e]
  · intro b _ hb;rw [y b hb,mul_zero]
  simp
lemma leafBill (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : leafBank x a u) (h : leaves x C ≤ 1) (m : C.card=6) (b : (bank x a u).card=28) :
    10 ≤ ∑ i ∈ C, reserve x a u i := by
  have line := leafLine g short hu p l h m
  have r (i : I) (hi : i ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ C, (E x 18 i j+E x 14 i j) := by
    have q := mem_compl.mp hi
    apply tokenSum g;rw [line,ite_eq_right q,ite_eq_right (show i∉C from fun e => q (p.sub e))]
  have t := sum_le_sum r
  rw [sum_const,nsmul_eq_mul,card_compl,b,Fintype.card_fin,sum_comm] at t
  norm_num at t
  have q (i : I) (hi : i ∈ C) : 2*(∑ j ∈ (bank x a u)ᶜ, (E x 18 j i+E x 14 j i)) ≤ 7+reserve x a u i := by
    rw [sum_congr rfl (fun j _ => by rw [Esymm x 18 j i,Esymm x 14 j i])]
    apply leafTicket g short (p.sub hi)
    rw [← sum_subset p.sub (f:=gap x i) (fun j hj n => by rw [gapRev];exact shardWall g hu p hj n hi),line,ite_eq_left hi]
  have z := sum_le_sum q;rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,m] at z;norm_num at z;linarith only [t,z]

end A25.EvenCase