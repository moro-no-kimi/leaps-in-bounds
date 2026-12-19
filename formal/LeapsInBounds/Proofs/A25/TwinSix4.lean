import LeapsInBounds.Proofs.A25.ShardGap4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

lemma bankSize (x : Code 54) (a : J) (hu : u=1 ∨ u= -1) :
    2*((bank x a u).card:ℤ)=54+u*s x a := by
  have h (i : I) : (if X x i a=u then (2:ℤ) else 0)=1+u*X x i a := by
    rcases hu with rfl|rfl <;> rcases Xpm x i a with q|q <;> rw [q] <;> decide
  have t := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at t
  unfold bank s;norm_num at t;rw [mul_comm 2];exact t
lemma bank28 (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) : (bank x a u).card ≤ 28 := by
  by_contra! bad
  obtain ⟨T,s,b⟩ := exists_subset_card_eq (show 29 ≤ (bank x a u).card by omega)
  obtain ⟨C,_,_,h,w,p⟩ := shardSmall g hu s 5 (by omega) 5 (by omega)
  have := shardSix g hu p l;omega
lemma largerBank (g : Good x) : ∃ a u, (u=1 ∨ u= -1) ∧ 28 ≤ (bank x a u).card := by
  have t : ∃ a, s x a≠0 := by
    by_contra! n;have h := (parity54 g).1;simp [A,n] at h
  obtain ⟨a,h⟩ := t
  have e := s_eq x a
  by_cases d : 0<s x a
  · exact ⟨a,1,.inl rfl,by have := bankSize (u:=1) x a (.inl rfl);omega⟩
  exact ⟨a,-1,.inr rfl,by have := bankSize (u:= -1) x a (.inr rfl);omega⟩

theorem twinSix (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : 28 ≤ (bank x a u).card) :
    ∃ C B w v, shard x a u C w ∧ shard x a u B v ∧ C.card=6 ∧ B.card=6 ∧ Disjoint C B := by
  have k := bank28 g hu l
  obtain ⟨F,b,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) 4 (by omega)
  have h : ∑ C ∈ F, C.card ≤ (bank x a u).card := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne)]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  have t (C : Finset I) (hc : C ∈ F) : 8 ≤ C.card+(if C.card=6 then 2 else 0) := by
    obtain ⟨w,z⟩ := (q C hc).2.2;have := shardGap g hu z l;split <;> omega
  have e := sum_le_sum t;rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,b] at e
  obtain ⟨C,hc,B,hb,n⟩ := one_lt_card.mp (show 1<(F.filter fun C => C.card=6).card by omega)
  obtain ⟨s1,h1⟩ := mem_filter.mp hc;obtain ⟨s2,h2⟩ := mem_filter.mp hb
  obtain ⟨w,p⟩ := (q C s1).2.2;obtain ⟨v,z⟩ := (q B s2).2.2
  exact ⟨C,B,w,v,p,z,h1,h2,r _ s1 _ s2 n⟩

end A25.EvenCase