import LeapsInBounds.Proofs.A25.ShardCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

/-- No linear algebra assumptions or spectral computation: one pivot removed per atom. -/
theorem shardPack (g : Good x) (hu : u=1 ∨ u= -1) (sub : T ⊆ bank x a u)
    (n : ℕ) (large : 24+n ≤ T.card) :
    ∃ F : Finset (Finset I), F.card=n ∧ (∀ C ∈ F, C ⊆ T ∧ atomBank x a C ∧ ∃ w, shard x a u C w) ∧
    ∀ C ∈ F, ∀ B ∈ F, C ≠ B → Disjoint C B := by
  induction n generalizing T with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨C,s,p⟩ := pickAtom x a (T:=T) (by omega)
    obtain ⟨w,z⟩ := circuitShard g hu (s.trans sub) p.1
    obtain ⟨i,hi⟩ := z.ne
    obtain ⟨F,b,q,d⟩ := ih (T:=T.erase i) ((erase_subset i T).trans sub) (by rw [card_erase_of_mem (s hi)];omega)
    have y (B : Finset I) (h : B ∈ F) : Disjoint C B := by
      obtain ⟨l,_,v,e⟩ := q B h
      have m : i ∉ B := fun t => (mem_erase.mp (l t)).1 rfl
      have r := shardCut g hu z e ⟨i,mem_sdiff.mpr ⟨hi,m⟩⟩
      have f := p.2 _ sdiff_subset r
      exact disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (f h1)).2 h2
    have nn : C ∉ F := fun h => (mem_erase.mp ((q C h).1 hi)).1 rfl
    refine ⟨insert C F,by rw [card_insert_of_notMem nn,b],?_,?_⟩
    · intro B h;rcases mem_insert.mp h with rfl|hb
      · exact ⟨s,p,_,z⟩
      exact ⟨(q B hb).1.trans (erase_subset _ _),(q B hb).2⟩
    intro A h B t ne
    rcases mem_insert.mp h with rfl|hA <;> rcases mem_insert.mp t with rfl|hB
    · contradiction
    · exact y _ hB
    · exact (y _ hA).symm
    exact d _ hA _ hB ne

lemma shardSmall (g : Good x) (hu : u=1 ∨ u= -1) (sub : T ⊆ bank x a u)
    (n : ℕ) (large : 24+n ≤ T.card) (d : ℕ) (bound : T.card < n*(d+1)) :
    ∃ C ⊆ T, atomBank x a C ∧ C.card ≤ d ∧ ∃ w, shard x a u C w := by
  obtain ⟨F,b,q,r⟩ := shardPack g hu sub n large
  have h : ∑ C ∈ F, C.card ≤ T.card := by
    rw [← card_biUnion (s:=F) (t:=fun C => C) (by intro C hc B hb ne;exact r C hc B hb ne)]
    exact card_le_card (biUnion_subset.mpr fun C hc => (q C hc).1)
  by_contra! none
  have l (C : Finset I) (hc : C ∈ F) : d+1 ≤ C.card := by
    obtain ⟨s,m,w,y⟩ := q C hc
    by_contra t;exact none C s m (by omega) w y
  have e := sum_le_sum l;rw [sum_const,smul_eq_mul,b] at e;omega

end A25.EvenCase