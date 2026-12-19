import LeapsInBounds.Proofs.A25.RentCap4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma levyShard (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (b : (bank x a u).card=28) :
    8*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, levy x i a := by
  have t := (shardFour g hu p).1
  by_cases m : C.card=4
  · have := levyFour g hu p m;omega
  by_cases n : C.card=5
  · obtain ⟨i,hi,l⟩ := fiveSpoke g hu p n
    have r := levySpoke g hu l b.le;rw [insert_erase hi] at r;omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · rcases cappedGap g hu p l with d|d
    · have := levyCap g hu p l d b;omega
    have := sum_nonneg (s:=C) fun i _ => levyPos g i a;omega
  push Not at l;obtain ⟨i,hi,h⟩ := l
  have := levyHeavy g hu p b.le hi h;omega

lemma levyPack (g : Good x) (hu : u=1 ∨ u= -1) (b : (bank x a u).card=28)
    (_h : 24 ≤ (bank x a u).card) :
    8*(7*((bank x a u).card:ℤ)-192) ≤ ∑ i ∈ bank x a u, levy x i a := by
  obtain ⟨F,n,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) ((bank x a u).card-24) (by omega)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have d := card_le_card incl;rw [card_biUnion dis] at d
  have v : ∑ C ∈ F, (C.card:ℤ) ≤ ((bank x a u).card:ℤ) := by exact_mod_cast d
  have k := sum_le_sum_of_subset_of_nonneg (f:=fun i => levy x i a) incl fun i _ _ => levyPos g i a
  rw [sum_biUnion dis] at k
  have y (C : Finset I) (hc : C ∈ F) : 8*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, levy x i a := by
    obtain ⟨w,p⟩ := (q C hc).2.2;exact levyShard g hu p b
  have z := (sum_le_sum y).trans k
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,n] at z
  omega

lemma levySite (g : Good x) (a : J) : 32*ev x a ≤ ∑ i, ev x a*levy x i a := by
  rcases classVal x a with t|t
  · simp [t]
  obtain ⟨u,hu,b⟩ := oddSite x a t
  have h := levyPack g hu (le_antisymm (allBanks g a hu) b) (by omega)
  have y := h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => levyPos g i a)
  simp only [t,one_mul,mul_one];have := allBanks g a hu;omega

lemma levyMatched (g : Good x) (e : 20 ≤ D x i (mate x i)) :
    ∑ a, ev x a*levy x i a ≤ 5*jointWaste x i := by
  have t := levySize g e
  have l (a : J) (_ : a ∈ univ) : ev x a*levy x i a ≤ if a ∈ same x i (mate x i) then duplex x i (mate x i) else 0 := by
    rw [levyFar g e];rcases classVal x a with y|y <;> rw [y] <;> split <;> omega
  have h := sum_le_sum l
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,same_size] at h
  exact h.trans t.2
lemma levySingle (g : Good x) (z : ∀ j, D x i j<20) :
    ∑ a, ev x a*levy x i a ≤ parityCount x*(2*deg x 14 i+4*deficit x i)+4*deficit x i := by
  have t : (∑ a, shade x i a) ≤ 1 := by
    by_cases d : 2 ≤ deg x 18 i
    · simpa [shade,d] using blindOne g d
    simp [shade,d]
  have w := defPos4 g i
  have y (a : J) (_ : a ∈ univ) : ev x a*levy x i a ≤ ev x a*(2*deg x 14 i+4*deficit x i)+4*deficit x i*shade x i a := by
    rw [levySolo z,singleRent];have h := mul_nonneg (show 0 ≤ 4*deficit x i by omega) (shadeNN x i a)
    rcases classVal x a with r|r <;> rw [r] <;> omega
  have h := sum_le_sum y;rw [sum_add_distrib,← sum_mul,← mul_sum] at h
  exact h.trans (add_le_add le_rfl (by nlinarith only [w,t]))

end A25.EvenCase