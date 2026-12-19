import LeapsInBounds.Proofs.A25.PulseGram4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def leanRoot (x : Code 54) (i : I) : Prop := deg x 18 i=5 ∧ deg x 14 i=0 ∧ ∀ w, D x i w<20
lemma leanRootExists (g : Good x) : ∃ i, leanRoot x i := by
  by_contra bad
  have z (i j : I) : choiceEdge x i j=0 := by
    unfold choiceEdge;split
    · rename_i h;obtain ⟨_,d,e,b,y,w⟩ := h
      by_cases t : deg x 14 i=0
      · exact False.elim (bad ⟨i,d,t,y⟩)
      have := deg_nn x 14 j;have := deg_nn x 14 i
      exact False.elim (bad ⟨j,e,by omega,w⟩)
    rfl
  have h := manyEdges g;simp [z] at h
lemma leanRootFacts (g : Good x) (p : leanRoot x i) : score x i=0 ∧ deg x 16 i ≤ 3 ∧
    H x i=18-8*deg x 16 i ∧ weightP x i=15+2*deg x 16 i := by
  obtain ⟨d,b,u⟩ := p
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r i=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := u j;split <;> omega
  have q := rowH g i;rw [d,b,z 20 (by decide),z 22 (by decide),z 24 (by decide)] at q
  have := (weightEq g i).1;have := cap16 g d
  rw [solo x u,deficit];omega
lemma leanRootMod (g : Good x) (p : leanRoot x i) :
    cusp x i % 4=0 ∧ (deg x 16 i ≤ 1 → cusp x i % 12=0) := by
  let F (a b : I) := if a<b then gap x i a*gap x a b*gap x i b else 0
  have e (a b : I) : gap x i a*gap x a b*gap x i b=F a b+F b a := by
    unfold F
    rcases lt_trichotomy a b with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst b;simp [gap]
    rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,gapRev x b a];ring
  have u : cusp x i=2*(∑ a, ∑ b, F a b) := by
    unfold cusp cone;simp only [e,sum_add_distrib];rw [two_mul];congr 1;rw [sum_comm]
  have y (v : I) : gap x i v=0 ∨ (gap x i v=2 ∧ D x i v=16) ∨ (gap x i v=3 ∧ D x i v=18) := by
    by_cases n : i=v
    · subst v;simp [gap]
    have h : D x i v ≠ 14 := by intro r;have t := degHere x i v;rw [r,p.2.1] at t;omega
    have := p.2.2 v;have := lengths g i v n;unfold gap;rw [ite_eq_right n];omega
  have z (a b : I) : 2 ∣ F a b ∧ (deg x 16 i ≤ 1 → 6 ∣ F a b) := by
    unfold F;split
    · rename_i h
      rcases y a with r|⟨r,f⟩|⟨r,f⟩ <;> rcases y b with t|⟨t,l⟩|⟨t,l⟩ <;> rw [r,t] <;> try omega
      · have k := card_le_card (show ({a,b}:Finset I) ⊆ shell x i 16 by
          intro v hv;rcases (show v=a ∨ v=b by simpa using hv) with rfl|rfl <;> simp [shell] <;> assumption)
        have := shell_card x i 16;rw [card_pair h.ne] at k;omega
      have w : gap x a b=0 := by simp [gap,h.ne,starClean g i p.1 a b f l h.ne]
      rw [w];norm_num
    simp
  have t : (2:ℤ) ∣ ∑ a, ∑ b, F a b := Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => (z a b).1
  refine ⟨by omega,fun k => ?_⟩
  have v : (6:ℤ) ∣ ∑ a, ∑ b, F a b := Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => (z a b).2 k
  omega

end A25.EvenCase