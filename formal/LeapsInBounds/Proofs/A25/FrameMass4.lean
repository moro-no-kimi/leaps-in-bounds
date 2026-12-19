import LeapsInBounds.Proofs.A25.Frame4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {f h : J → ℤ}
lemma rAbs (x : Code 54) (f h : J → ℤ) (i : I) : |rEval x f h i| ≤ rCost x f h := by
  unfold rEval rCost
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro a _;rw [abs_mul,show |X x i a|=1 by rcases Xpm x i a with l|l <;> simp [l],one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro b _;rw [abs_mul,show |X x i b|=1 by rcases Xpm x i b with l|l <;> simp [l],mul_one]
lemma rShort (g : Good x) (p : Frame x f h) (l : rCost x f h<40) (z : leanRoot x i) :
    rEval x f h i= -24 := by
  have m := remainderMass g z f h
  change rEval x f h i+_=_ at m
  rw [rActive g p z] at m
  have k := (leanRootFacts g z).2.1
  have n := deg_nn x 16 i;have q := rQuiet g p z
  have u := abs_le.mp (rAbs x f h i)
  generalize deg x 16 i=c at *;generalize ip (X x i) f=v at *
  have t : -12 < v ∧ v < 12 := by constructor <;> nlinarith
  rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show v= -8 ∨ v= -4 ∨ v=0 ∨ v=4 ∨ v=8 by omega) with rfl|rfl|rfl|rfl|rfl <;> norm_num at m <;> omega
lemma rWedge (g : Good x) (p : Frame x f h) :
    ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ remainder x f h a b≠0 ∧ remainder x f h a c≠0 := by
  by_contra! bad
  let R := remainder x f h
  have d (a b : J) : 8 ∣ R a b := by
    by_cases e : R a b=0
    · rw [e];exact dvd_zero _
    have hs : ∑ c, R a c=R a b := by
      apply sum_eq_single_of_mem b (mem_univ b)
      intro c _ cb
      by_cases h : a=c
      · subst c;exact rDiag p a
      exact bad a b c (by rintro rfl;exact e (rDiag p a)) h cb.symm e
    rw [← hs];exact rRow g p a
  let F (a b : J) := if a<b then R a b else 0
  have v (a b : J) : R a b=F a b+F b a := by
    unfold F;rcases lt_trichotomy a b with y|y|y
    · simp [y,not_lt.mpr y.le]
    · subst b;simp [R,rDiag p]
    simp [y,not_lt.mpr y.le];exact rSymm x f h a b
  have ef : 8 ∣ ∑ a, ∑ b, F a b := by
    apply dvd_sum;intro a _;apply dvd_sum;intro b _;unfold F;split
    · exact d a b
    exact dvd_zero _
  obtain ⟨a,t,w⟩ := p.pivot
  have a0 : s x a=0 := by rw [p.active];rcases p.sites a with l|l <;> omega
  have m := anchoredParity g a f h a0 t (by have := p.active a;omega) (rFour p) w
  change (∑ b, ∑ c, R b c)%16=8 at m
  simp only [v,sum_add_distrib] at m
  rw [show (∑ b, ∑ c, F c b) = ∑ b, ∑ c, F b c by rw [sum_comm]] at m;omega

end A25.EvenCase
