import LeapsInBounds.Proofs.A25.SplitPrice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma evenGraph (T : Finset J) (M : J → J → ℤ)
    (sy : ∀ b c, M b c=M c b) (nn : ∀ b c, M b c=0 ∨ M b c=1)
    (di : ∀ b ∈ T, M b b=0) (even : ∀ b ∈ T, (∑ c ∈ T, M b c)%2=0)
    (tot : (∑ b ∈ T, ∑ c ∈ T, M b c) ≤ 4) : ∀ b ∈ T, ∀ c ∈ T, M b c=0 := by
  let D (b : J) := ∑ c ∈ T, M b c
  have pos (b c : J) : 0 ≤ M b c := by have := nn b c;omega
  intro b hb c hc
  by_contra n
  have bc : b≠c := by rintro rfl;exact n (di b hb)
  have row (a : J) (ha : a ∈ T) : M a b+M a c+(if a=b then D b-1 else 0)+(if a=c then D c-1 else 0) ≤ D a := by
    by_cases ab : a=b
    · subst a;rw [ite_eq_left rfl,ite_eq_right bc,di b hb];have := nn b c;omega
    by_cases ac : a=c
    · subst a;rw [ite_eq_right ab,ite_eq_left rfl,di c hc];have := nn c b;omega
    rw [ite_eq_right ab,ite_eq_right ac,add_zero,add_zero,← sum_pair bc]
    exact sum_le_sum_of_subset_of_nonneg (f:=M a) (show ({b,c} : Finset J) ⊆ T by intro v hv;rcases (show v=b ∨ v=c by simpa using hv) with rfl|rfl <;> assumption) fun v _ _ => pos a v
  have t := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left hb,ite_eq_left hc] at t
  have y (a : J) : (∑ v ∈ T, M v a)=D a := sum_congr rfl fun v _ => sy v a
  rw [y,y] at t
  have u : M b c ≤ D b := single_le_sum (f:=M b) (fun v _ => pos b v) hc
  have l : M c b ≤ D c := single_le_sum (f:=M c) (fun v _ => pos c v) hb
  rw [sy c b] at l;have := nn b c;have := even b hb;have := even c hc;unfold D at *;omega

lemma snagEven (T : Finset J) (M : J → J → ℤ) (X : J → ℤ)
    (sy : ∀ a b, M a b=M b a) (sg : ∀ a ∈ T, ∀ b ∈ T, M a b=1 ∨ M a b= -1)
    (sx : ∀ a, X a=1 ∨ X a= -1) (line : ∀ a ∈ T, (∑ c ∈ T, M a c*X c)%4=0)
    (a b : J) (ha : a ∈ T) (hb : b ∈ T) : (∑ c ∈ T, snag M a b c)%2=0 := by
  have v (c : J) (hc : c ∈ T) : 4 ∣ M a b*(M b c*X c)-M a c*X c-2*snag M a b c := by
    unfold snag; rw [sy c a]; rcases sg a ha b hb with u|u <;> rcases sg b hb c hc with w|w <;>
      rcases sg a ha c hc with y|y <;> rcases sx c with z|z <;> rw [u,w,y,z] <;> decide
  have h := dvd_sum v;rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at h
  have := line a ha;have := line b hb;rcases sg a ha b hb with u|u <;> rw [u] at h <;> omega

end A25.EvenCase