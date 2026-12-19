import LeapsInBounds.Proofs.A25.RebateSolo4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


lemma duoSpareCell (x : Code 54) (i j k l : I) (a : J) :
    (∑ v ∈ (quad i j k l)ᶜ, ev x a*blind x v a) ≤ spare x i j k l :=
  sum_le_sum fun v _ => single_le_sum (f:=fun c => ev x c*blind x v c) (fun c _ => (blindCell x v c).1) (mem_univ a)

lemma duoCover (g : Good x) (n : 256 ≤ N x 18) (h : Duo x i j k l) (z : ev x a=1)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) :
    (i ∈ bank x a u ∧ j ∈ bank x a u) ∨ (k ∈ bank x a u ∧ l ∈ bank x a u) := by
  obtain ⟨_,_,b,r,d,f,w⟩ := duoTop g n h
  have dark : ¬lightBank x a u := by
    intro t;have := hardPrice g hu t m;have v := duoMass g h;dsimp only at v;omega
  unfold lightBank at dark;push Not at dark;obtain ⟨v,hv,y⟩ := dark
  have mem : v ∈ quad i j k l := by
    by_contra bad
    have a0 := single_le_sum (s:=(quad i j k l)ᶜ) (f:=fun t => ev x a*blind x t a)
      (fun t _ => (blindCell x t a).1) (mem_compl.mpr bad)
    have t := a0.trans (duoSpareCell x i j k l a);rw [blindTip hv y,z] at t;omega
  have mateIn (t : I) (p : D x v t=20) : t ∈ bank x a u := by
    by_contra e;have := y t e;omega
  simp only [quad,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact .inl ⟨hv,mateIn _ h.e⟩
  · exact .inl ⟨mateIn _ (by rw [Dsymm,h.e]),hv⟩
  · exact .inr ⟨hv,mateIn _ h.f⟩
  exact .inr ⟨mateIn _ (by rw [Dsymm,h.f]),hv⟩

lemma duoBare (g : Good x) (n : 256 ≤ N x 18) (h : Duo x i j k l) :
    deg x 14 i=0 ∧ deg x 14 j=0 := by
  obtain ⟨_,o,b,r,d,f,w⟩ := duoTop g n h
  have h0 : ∃ c, ev x c=1 ∧ x k c≠x l c := by
    by_contra! bad
    have t : parityCount x=activeSame x k l := by
      unfold activeSame same;rw [sum_filter];apply sum_congr rfl;intro c _
      rcases classVal x c with v|v
      · rw [v];split <;> rfl
      rw [ite_eq_left (bad c v)]
    have := activeSameBound x k l;have := h.f;omega
  obtain ⟨a,z,e⟩ := h0
  obtain ⟨u,hu,m,_⟩ := midActive g a z
  have y := (duoCover g n h z hu m).resolve_right (fun t => e (sameSide t.1 t.2))
  have c := duoCell g h z u
  have t := (duoSpareCell x i j k l a).trans w
  rw [show Z x k l a=0 from ite_eq_right e,show Z x i j a=1 from ite_eq_left (sameSide y.1 y.2),
      show blockPair x i j=1 by rw [blockPair,d];decide] at c
  have s : (∑ v ∈ bank x a u, shut x a u v) ≤ 1 := by omega
  have := deg_nn x 18 i;have := deg_nn x 18 j
  exact ⟨soloNoMark g hu m r s b y.1 (by omega),soloNoMark g hu m r s b y.2 (by omega)⟩

end A25.EvenCase
