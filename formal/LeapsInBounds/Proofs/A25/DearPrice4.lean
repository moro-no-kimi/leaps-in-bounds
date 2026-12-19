import LeapsInBounds.Proofs.A25.PriceResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma dearPack (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28)
    (P Q : I → ℤ) (pn : ∀ i, 0 ≤ P i) (qn : ∀ i, 0 ≤ Q i)
    (six : ∀ C, groupSix x a u C → 10 ≤ ∑ i ∈ C, P i)
    (cost : ∀ C w, shard x a u C w → C.card ≤ 8 → 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, Q i)) :
    30 ≤ (∑ i ∈ bank x a u, P i) ∨ 52 ≤ ∑ i ∈ bank x a u, Q i := by
  by_cases big : 30 ≤ (∑ i ∈ bank x a u, P i)
  · exact .inl big
  right
  obtain ⟨F,b,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have h : ∑ C ∈ F, C.card ≤ 28 := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne),← m]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have f := sum_le_sum_of_subset_of_nonneg (f:=P) incl fun i _ _ => pn i
  have y := sum_le_sum_of_subset_of_nonneg (f:=Q) incl fun i _ _ => qn i
  rw [sum_biUnion dis] at f y
  have quota (C : Finset I) (hc : C ∈ F) : (if C.card=6 then (10:ℤ) else 0) ≤ ∑ i ∈ C, P i := by
    split
    · exact six C ⟨by assumption,(q C hc).2.2⟩
    exact sum_nonneg fun i _ => pn i
  have cut := (sum_le_sum quota).trans f;rw [← sum_filter,sum_const,nsmul_eq_mul] at cut
  have total : ∑ C ∈ F, (C.card:ℤ) ≤28 := by exact_mod_cast h
  have top (C : Finset I) (hc : C ∈ F) : 8 ≤ (C.card:ℤ)+(if C.card=6 then (2:ℤ) else 0) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;have := shardGap g hu z l;split <;> omega
  have v (C : Finset I) (hc : C ∈ F) : C.card≤8 := by
    have t := single_le_sum (f:=fun A : Finset I => (A.card:ℤ)+(if A.card=6 then (2:ℤ) else 0)-8)
      (fun A ha => sub_nonneg.mpr (top A ha)) hc
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b] at t
    split at t <;> omega
  have k (C : Finset I) (hc : C ∈ F) : 3*(C.card:ℤ) ≤ 8+(∑ i ∈ C, Q i) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;exact cost C w z (v C hc)
  simp only [id_eq] at y
  have l0 := sum_le_sum top
  rw [sum_const,nsmul_eq_mul,b,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at l0
  have t := sum_le_sum k;rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,b] at t;omega

lemma dearPrice (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28) :
    30 ≤ N x 14+(∑ v, residualD x v) ∨ 52 ≤ N x 14+4*(∑ v ∈ bank x a u, tired x v) := by
  have h := dearPack g hu l m (sixPay x a u) (shardPay x a u) (sixNN x a u) (richNN x a u) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1) (fun _ _ => richNormal g hu l m)
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have := offBound x a u
  unfold shardPay sixPay at h;simp only [sum_add_distrib,← mul_sum] at h;omega

lemma tiredOrder (x : Code 54) (T : Finset I) :
    (∑ v ∈ T, tired x v) ≤ ∑ v, tired x v :=
  sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun v _ _ => tiredNN x v)

lemma farTired (g : Good x) (e : 20 ≤ D x i j) : residualD x i=0 ∧ tired x i=1 := by
  have d : deg x 18 i<4 := lt_of_not_ge fun h => (fourShort g h j).not_ge e
  unfold residualD tired;split_ifs <;> omega

lemma tiredOut (g : Good x) (e : 20 ≤ D x i j) (h : i ∉ C) :
    1+(∑ v ∈ C, tired x v) ≤ ∑ v, tired x v := by
  have t := tiredOrder x (insert i C);rwa [sum_insert h,(farTired g e).2] at t

end A25.EvenCase
