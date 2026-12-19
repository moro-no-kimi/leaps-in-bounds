import LeapsInBounds.Proofs.A25.FrameMass4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma threeMass (M : J → J → ℤ) (nn : ∀ a b, 0 ≤ M a b) (sy : ∀ a b, M a b=M b a)
    {a b c : J} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    2*(M a b+M a c+M b c) ≤ ∑ i, ∑ j, M i j := by
  have pair (i j k : J) (n : j≠k) : M i j+M i k ≤ ∑ l, M i l := by
    rw [← sum_pair n];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => nn i l
  have t := sum_le_sum_of_subset_of_nonneg (f:=fun i => ∑ j, M i j) (subset_univ ({a,b,c} : Finset J))
    fun i _ _ => sum_nonneg fun j _ => nn i j
  rw [sum_insert (by simp [ab,ac]),sum_pair bc] at t
  linarith only [t,pair a b c bc,pair b a c ac,pair c a b ab,sy b a,sy c a,sy c b]
lemma tripleCorr (g : Good x) {a b c : J} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    |t x a b|+|t x a c|+|t x b c| < 34 := by
  have u := threeMass (loss x) (fun i j => (lossSize x i j).1) (lossSymm x) ab ac bc
  rw [lossTotal g] at u
  have q : missing x ≤ 256 := by
    have m := scoreEq g;norm_num at m;have := (noNegativeTotal g).1;have := (parityGrid g).1
    unfold missing;nlinarith only [m,‹0 ≤ S x›,‹4*parityCount x ≤ A x›,sq_nonneg (parityCount x-11)]
  have m (v w : J) (n : v≠w) : 20*|t x v w| ≤ loss x v w+104 := by
    simp only [loss,liftR,resid,diagU,ite_eq_right n,mul_zero,sub_zero,add_zero]
    have r : withinCol x v w ≤ 1 := by unfold withinCol;split <;> decide
    rcases le_total (t x v w) 0 with h|h
    · rw [abs_of_nonpos h];nlinarith only [r,sq_nonneg (t x v w+10)]
    rw [abs_of_nonneg h];nlinarith only [r,sq_nonneg (t x v w-10)]
  have := m a b ab;have := m a c ac;have := m b c bc;omega

theorem flexibleTriple (g : Good x) {a b c : J} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (u v : ℤ) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) :
    ∃ i, leanRoot x i ∧ (X x i a*X x i b≠u ∨ X x i a*X x i c≠v) := by
  by_contra! rigid
  let F (i : I) := 1+u*(X x i a*X x i b)+v*(X x i a*X x i c)+u*v*(X x i b*X x i c)
  have f (i : I) : F i=(1+u*(X x i a*X x i b))*(1+v*(X x i a*X x i c)) := by
    unfold F;rcases Xpm x i a with m|m <;> rw [m] <;> ring
  have low (i : I) : 0 ≤ F i := by
    rw [f];apply mul_nonneg
    · rcases hu with rfl|rfl <;> rcases Xpm x i a with y|y <;> rcases Xpm x i b with z|z <;> rw [y,z] <;> decide
    rcases hv with rfl|rfl <;> rcases Xpm x i a with y|y <;> rcases Xpm x i c with z|z <;> rw [y,z] <;> decide
  have hit (i : I) (z : leanRoot x i) : 4 ≤ F i := by
    obtain ⟨l,r⟩ := rigid i z;rw [f,l,r];rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide
  have q := rootPrice g F low hit
  simp only [F,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at q
  have r := tripleCorr g ab ac bc
  have m (i j : J) : t x i j ≤ |t x i j| ∧ -t x i j ≤ |t x i j| := ⟨le_abs_self _,neg_le_abs _⟩
  have := m a b;have := m a c;have := m b c
  change 88 ≤ 54*1+u*t x a b+v*t x a c+u*v*t x b c at q
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num at q <;> omega

end A25.EvenCase