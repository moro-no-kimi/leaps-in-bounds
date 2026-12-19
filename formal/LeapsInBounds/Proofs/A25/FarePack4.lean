import LeapsInBounds.Proofs.A25.FareBlock4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma tariffShard (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (b : (bank x a u).card=28) :
    8*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, tariff x i a := by
  have t := (shardFour g hu p).1
  by_cases m : C.card=4
  · have := tariffFour g hu p m;omega
  by_cases n : C.card=5
  · obtain ⟨i,hi,l⟩ := fiveSpoke g hu p n
    have r := tariffSpoke g hu l b.le;rw [insert_erase hi] at r;omega
  by_cases d : C.card=6
  · rcases doubleHeavy g hu p d with ⟨f,r,l⟩|⟨i,hi,j,hj,ne,s,t⟩
    · have := tariffCap g hu r l d b;omega
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun k => tariff x k a) (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,hi,hj]) (fun k _ _ => tariffPos g k a)
    rw [sum_pair ne] at z;have := tariffHeavy g hu p hi s;have := tariffHeavy g hu p hj t;omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · have := cappedGap g hu p l;have := sum_nonneg (s:=C) fun i _ => tariffPos g i a;omega
  push Not at l;obtain ⟨i,hi,h⟩ := l
  have := tariffHeavy g hu p hi h
  have := single_le_sum (f:=fun k => tariff x k a) (fun k _ => tariffPos g k a) hi;omega

lemma tariffPack (g : Good x) (hu : u=1 ∨ u= -1) (b : (bank x a u).card=28)
    (_h : 24 ≤ (bank x a u).card) :
    8*(7*((bank x a u).card:ℤ)-192) ≤ ∑ i ∈ bank x a u, tariff x i a := by
  obtain ⟨F,n,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) ((bank x a u).card-24) (by omega)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have d := card_le_card incl;rw [card_biUnion dis] at d
  have v : ∑ C ∈ F, (C.card:ℤ) ≤ ((bank x a u).card:ℤ) := by exact_mod_cast d
  have k := sum_le_sum_of_subset_of_nonneg (f:=fun i => tariff x i a) incl fun i _ _ => tariffPos g i a
  rw [sum_biUnion dis] at k
  have y (C : Finset I) (hc : C ∈ F) : 8*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, tariff x i a := by
    obtain ⟨w,p⟩ := (q C hc).2.2;exact tariffShard g hu p b
  have z := (sum_le_sum y).trans k
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,n] at z
  omega

def pref (x : Code 54) (i : I) (a : J) : ℤ := if X x i a*s x a=2 then 1 else 0
def seats (x : Code 54) (i : I) := ∑ a, pref x i a
lemma prefEq (g : Good x) (i : I) (a : J) : 4*pref x i a=2*ev x a+X x i a*s x a ∧ pref x i a ≤ ev x a := by
  have := s_eq x a;norm_num at this;unfold pref ev
  rcases Xpm x i a with h|h <;> rcases flatCol g a with t|t|t <;> rw [t,h] <;> norm_num <;> omega
lemma seatsEq (g : Good x) (i : I) : 4*seats x i=2*parityCount x+H x i := by
  unfold seats parityCount H;rw [mul_sum,mul_sum,← sum_add_distrib];exact sum_congr rfl fun a _ => (prefEq g i a).1
lemma tariffSite (g : Good x) (a : J) : 32*ev x a ≤ ∑ i, pref x i a*tariff x i a := by
  have pos (i : I) : 0 ≤ pref x i a*tariff x i a := mul_nonneg (by unfold pref;split <;> decide) (tariffPos g i a)
  rcases classVal x a with t|t
  · rw [t,mul_zero];exact sum_nonneg fun i _ => pos i
  obtain ⟨u,hu,b⟩ := oddSite x a t
  have m := le_antisymm (allBanks g a hu) b
  have h := tariffPack g hu m (by omega)
  have z : u*s x a=2 := by have := bankSize x a hu;rcases hu with rfl|rfl <;> norm_num at * <;> omega
  have y := sum_le_sum_of_subset_of_nonneg (f:=fun i => pref x i a*tariff x i a) (subset_univ (bank x a u)) fun i _ _ => pos i
  rw [sum_congr rfl (fun i hi => show pref x i a*tariff x i a=tariff x i a by rw [pref,onBank.mp hi,z,ite_eq_left rfl,one_mul])] at y
  omega

end A25.EvenCase
