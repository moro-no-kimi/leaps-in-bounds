import LeapsInBounds.Proofs.A25.Debt4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54}

lemma debtSupport (g : Good x) :
    24*(∑ i ∈ debt x, H x i) ≤ ((debt x).card:ℤ)*(496-8*S x) := by
  let f (i : I) := if i ∈ debt x then H x i else 0
  have a (i : I) : 12*(f i + f (mate x i)) ≤ if i ∈ debt x then 496-8*S x else 0 := by
    unfold f; simp only [debtMate g]; split
    · rename_i h; have := supportPay g (mem_filter.mp h).2.1; omega
    decide
  have h := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [← mul_sum,pairSum g] at h
  simp only [f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at h; omega
lemma parity54 (g : Good x) : A x % 8 = 4 ∧ S x % 2 = 0 := by
  have a := momentA g; norm_num at a
  have s : S x = 810-3*N x 18 + N x 14-8*N x 20-15*N x 22-24*N x 24 := by
    simp only [S,score,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,N]
    ring
  have := countEven x 14 (by decide); have := countEven x 18 (by decide); have := countEven x 22 (by decide)
  omega

lemma debtScalar (n a s h : ℤ) (nn : 0 ≤ n) (nu : n ≤ 54) (b : 8*s+3*a ≤ 396)
    (pa : a%8=4) (ps : s%2=0) (q : 18*n ≤ 4*s+h) (k : 20*n ≤ h)
    (pay : 24*h ≤ n*(496-8*s))
    (p : ∀ r t : ℤ, 2*r*t*h ≤ r^2*a+t^2*n*(n+8)) :
    -2 ≤ s ∧ a ≤ 132 ∧ n ≤ 3 := by
  have t : -3 ≤ s := by
    by_contra! low
    rcases (show n ≤ 2 ∨ (3 ≤ n ∧ n ≤ 7) ∨ (8 ≤ n ∧ n ≤ 23) ∨ 24 ≤ n by omega) with u|u|u|u
    · nlinarith only [low,pay,q,mul_nonneg (show 0 ≤ 2-n by omega) (show 0 ≤ 496-8*s by omega)]
    · nlinarith only [low,q,b,p 1 2,mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ 7-n by omega)]
    · nlinarith only [low,q,b,p 1 1,mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ 23-n by omega)]
    nlinarith only [low,q,b,p 2 1,mul_nonneg (show 0 ≤ n-24 by omega) (show 0 ≤ 54-n by omega)]
  have ma : a ≤ 132 := by omega
  have mn : n ≤ 3 := by
    by_contra! bad
    rcases (show n=4 ∨ (5 ≤ n ∧ n ≤ 24) ∨ 25 ≤ n by omega) with u|u|u
    · subst n; nlinarith only [ma,k,p 3 5]
    · nlinarith only [ma,k,p 1 1,mul_nonneg (show 0 ≤ n-5 by omega) (show 0 ≤ 24-n by omega)]
    nlinarith only [ma,k,p 2 1,mul_nonneg (show 0 ≤ n-25 by omega) (show 0 ≤ 54-n by omega)]
  exact ⟨by omega,ma,mn⟩

theorem debtLower (g : Good x) : -2 ≤ S x ∧ A x ≤ 132 ∧ (debt x).card ≤ 3 := by
  have t := scoreEq g; norm_num at t; have := (columns54 g).1
  have u := debtScalar (debt x).card (A x) (S x) _ (by omega)
    (by have := card_le_univ (debt x); simp at this; omega) (by omega) (parity54 g).1 (parity54 g).2
    (debtTotal g).1 (debtTotal g).2 (debtSupport g) (debtProjection g)
  omega
lemma pairFloor (g : Good x) (i : I) : -1 ≤ score x i + score x (mate x i) := by
  by_contra! bad
  obtain ⟨p,q⟩ := sharpPay g i (by omega)
  have := supportPay g p; have := (debtLower g).1; omega

theorem noNegativeTotal (g : Good x) :
    0 ≤ S x ∧ S x ≤ 32 ∧ A x ≤ 132 ∧ (debt x).card ≤ 3 ∧ 1729+8*S x ≤ ∑ i, (H x i-2)*(H x i-18) := by
  have f (i : I) : (if i ∈ debt x then (-1:ℤ) else 0) ≤ score x i+score x (mate x i) := by
    split
    · exact pairFloor g i
    rename_i h; by_contra! l; exact h (mem_filter.mpr ⟨mem_univ _,(sharpPay g i l).1,l⟩)
  have t := sum_le_sum (s:=univ) (fun i _ => f i)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,pairSum g] at t
  have u := (debtLower g).2
  have l : 0 ≤ S x := by have := (parity54 g).2; unfold S at *; omega
  exact ⟨l,(scoreFloor g).1,u.1,u.2,varianceCost g l⟩
end A25.EvenCase