import LeapsInBounds.Proofs.A25.SpokeTwenty4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

open Classical in
noncomputable def shut (x : Code 54) (a : J) (u : ℤ) (i : I) : ℤ := if blocked x a u i then 1 else 0
lemma shutNN (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ shut x a u i := by unfold shut;split <;> decide
lemma shutOne (e : blocked x a u i) : shut x a u i=1 := by rw [shut,ite_eq_left e]

lemma darkShard (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : (bank x a u).card=28)
    (z : N x 14 < 20) : 8 ≤ (C.card:ℤ)+(∑ i ∈ C, shut x a u i)+
      (if 10 ≤ (∑ i ∈ C, sixPay x a u i) then 2 else 0) := by
  have b := sum_nonneg (s:=C) fun v _ => shutNN x a u v
  have t := (shardFour g hu p).1
  by_cases y : C.card=4
  · rw [sum_congr rfl (fun i hi => shutOne (blockedFour g hu p y i hi)),sum_const,nsmul_eq_mul];split <;> omega
  by_cases d : C.card=5
  · obtain ⟨i,_,l⟩ := fiveSpoke g hu p d
    exact (not_le.mpr z (spokeTwenty g hu l m.le)).elim
  by_cases k : C.card=6
  · rcases doubleHeavy g hu p k with ⟨f,r,l⟩|⟨i,hi,j,hj,ne,s,t⟩
    · rw [ite_eq_left (localSix g hu r l k m).1];omega
    have o := sum_le_sum_of_subset_of_nonneg (f:=shut x a u) (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,hi,hj])
      (fun k _ _ => shutNN x a u k)
    rw [sum_pair ne,shutOne (blockedHeavy g hu p hi s),shutOne (blockedHeavy g hu p hj t)] at o;split <;> omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · have := cappedGap g hu p l;split <;> omega
  push Not at l;obtain ⟨i,hi,h⟩ := l
  have f := single_le_sum (f:=shut x a u) (fun k _ => shutNN x a u k) hi
  rw [shutOne (blockedHeavy g hu p hi h)] at f;split <;> omega

theorem darkCount (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (z : N x 14 < 20) :
    ∃ r : ℤ, 0 ≤ r ∧ 10*r ≤ N x 14+(∑ i, residualD x i) ∧ 4 ≤ 2*r+(∑ i ∈ bank x a u, shut x a u i) := by
  obtain ⟨F,n,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have d := card_le_card incl;rw [card_biUnion dis] at d
  have v : ∑ C ∈ F, (C.card:ℤ) ≤ ((bank x a u).card:ℤ) := by exact_mod_cast d
  have k := sum_le_sum_of_subset_of_nonneg (f:=shut x a u) incl fun i _ _ => shutNN x a u i
  have y := sum_le_sum_of_subset_of_nonneg (f:=sixPay x a u) incl fun i _ _ => sixNN x a u i
  rw [sum_biUnion dis] at k y;simp only [id_eq] at k y
  have h := sum_le_sum (s:=F) (fun C hc => darkShard g hu (Classical.choose_spec (q C hc).2.2) m z)
  have e (C : Finset I) (_ : C ∈ F) : (if 10 ≤ (∑ i ∈ C, sixPay x a u i) then (10:ℤ) else 0) ≤ ∑ i ∈ C, sixPay x a u i := by
    split;assumption;exact sum_nonneg fun i _ => sixNN x a u i
  have t := (sum_le_sum e).trans y
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,n] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul] at t
  refine ⟨((F.filter fun C => 10 ≤ ∑ i ∈ C, sixPay x a u i).card:ℤ),by omega,?_,by omega⟩
  have o := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) fun i _ _ => residualNN x i
  have := offBound x a u
  unfold sixPay at *;rw [sum_add_distrib] at t;omega

end A25.EvenCase
