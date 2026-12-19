import LeapsInBounds.Proofs.A25.CapJoint4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma sideTax (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (b : (bank x a u).card ≤ 32) :
    (if (bank x a u).card ≤ 31 then 5 else 4)*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, jointFee x i := by
  have t := (shardFour g hu p).1
  by_cases m : C.card=4
  · have := fourCost g hu p m;split <;> omega
  by_cases n : C.card=5
  · obtain ⟨i,hi,l⟩ := fiveSpoke g hu p n
    have r := spokeCost g hu l b;rw [insert_erase hi] at r;split <;> omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · rcases cappedGap g hu p l with d|d
    · have := capPrice g hu p l d;split <;> omega
    have := sum_nonneg (s:=C) fun i _ => jointFree g i;split <;> omega
  push Not at l;obtain ⟨i,hi,h⟩ := l
  have := heavyCost g hu p b hi h;split <;> omega

lemma packTax (g : Good x) (hu : u=1 ∨ u= -1) (b : (bank x a u).card ≤ 32)
    (h : 24 ≤ (bank x a u).card) :
    (if (bank x a u).card ≤ 31 then 5 else 4)*(7*((bank x a u).card:ℤ)-192) ≤ ∑ i ∈ bank x a u, jointFee x i := by
  obtain ⟨F,n,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) ((bank x a u).card-24) (by omega)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have d := card_le_card incl;rw [card_biUnion dis] at d
  have v : ∑ C ∈ F, (C.card:ℤ) ≤ ((bank x a u).card:ℤ) := by exact_mod_cast d
  have k := sum_le_sum_of_subset_of_nonneg (f:=jointFee x) incl fun i _ _ => jointFree g i
  rw [sum_biUnion dis] at k
  have y (C : Finset I) (hc : C ∈ F) : (if (bank x a u).card ≤ 31 then 5 else 4)*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, jointFee x i := by
    obtain ⟨w,p⟩ := (q C hc).2.2;exact sideTax g hu p b
  have z := (sum_le_sum y).trans k
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,n] at z
  split_ifs at z ⊢ <;> omega

lemma bank32 (g : Good x) (hu : u=1 ∨ u= -1) (a : J) : (bank x a u).card ≤ 32 := by
  have z : s x a ^ 2 ≤ A x := single_le_sum (f:=fun b => s x b ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
  have l := z.trans (debtLower g).2.1
  have r := bankSize x a hu
  by_contra! n;rcases hu with rfl|rfl <;> norm_num at r
  · have y : 12 ≤ s x a := by omega
    nlinarith
  have y : s x a ≤ -12 := by omega
  nlinarith

lemma gridBudget (g : Good x) : 8*S x+3*(A x-4*parityCount x)+4*(parityCount x-11)^2+missing x=256 := by
  have h := scoreEq g;norm_num at h;unfold missing;linarith only [h]

lemma highBank (g : Good x) (hu : u=1 ∨ u= -1) (h : (bank x a u).card=29) : S x ≤ 26 := by
  have y := bankSize x a hu;rw [h] at y
  have d : s x a=4 ∨ s x a= -4 := by rcases hu with rfl|rfl <;> norm_num at y <;> omega
  have t : (16:ℤ) ≤ s x a^2-4*ev x a := by
    have z := s_eq x a;norm_num at z;unfold ev;rcases d with r|r <;> rw [r] <;> norm_num <;> omega
  have p := t.trans (single_le_sum (f:=fun b => s x b^2-4*ev x b) (fun b _ => sub_nonneg.mpr (a_small54 x b)) (mem_univ a))
  rw [sum_sub_distrib,← mul_sum] at p
  change 16 ≤ A x-4*parityCount x at p
  have := (parityGrid g).2.2;have := gridBudget g;have := sq_nonneg (parityCount x-11);omega

theorem allBanks (g : Good x) (a : J) (hu : u=1 ∨ u= -1) : (bank x a u).card ≤ 28 := by
  by_contra! h
  have r := packTax g hu (bank32 g hu a) (by omega)
  have y := r.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => jointFree g i)
  rw [jointFeeSum g] at y
  have := (scoreFloor g).1;have := highBank g (a:=a) hu;split at y <;> omega

end A25.EvenCase
