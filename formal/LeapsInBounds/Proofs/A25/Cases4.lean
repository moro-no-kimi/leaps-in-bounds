import LeapsInBounds.Proofs.A25.Hubs4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 54}

lemma countEven (x : Code 54) (n : ℤ) (p : 0 < n) : N x n % 2 = 0 := by
  let F (i j : I) := if i < j then E x n i j else 0
  have e (i j : I) : E x n i j = F i j + F j i := by
    unfold F; rw [Esymm x n j i]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j; simp [E,Dself,ne_of_lt p]
    simp [h,not_lt.mpr h.le]
  have u : N x n = 2*(∑ i, ∑ j, F i j) := by
    unfold N deg; simp only [e,sum_add_distrib]; rw [two_mul]; congr 1; rw [sum_comm]
  rw [u]; omega
lemma scoreFloor (g : Good x) : S x ≤ 32 ∧ (S x = 32 → A x = 44 ∧ B x = 584) := by
  let k := ∑ a, ev x a
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => small_pair54 x a b))
  have l := sum_le_sum (s:=univ) (fun a _ => a_small54 x a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h l
  have e := energy_eq g; norm_num at e; unfold energy at e
  have y : 716 + 4*(k-11)^2 + 3*(A x-4*k) ≤ B x+3*A x := by unfold k; nlinarith only [h,e]
  have a : 4*k ≤ A x := l
  have z := scoreEq g; norm_num at z
  constructor
  · nlinarith only [y,a,z,sq_nonneg (k-11)]
  intro s
  have u : k=11 := by nlinarith only [y,a,z,s,sq_nonneg (k-11)]
  rw [u] at y a; norm_num at y; omega

theorem extremeRegular (g : Good x) (d : N x 18 = 270) (b : N x 14 = 32) :
    A x = 44 ∧ B x = 584 ∧ N x 16 = 100 := by
  obtain ⟨s,a,_⟩ := regularTotals g d
  obtain ⟨u,v⟩ := (scoreFloor g).2 (s.trans b)
  exact ⟨u,v,by omega⟩

/-- Remaining necessary cases, including the equality endpoint. Not an upper bound. -/
theorem cases53 (bad : ¬ UpperBound 25 12 53) :
    ∃ y : Code 54, Good y ∧ 21 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
      ((164 ≤ N y 18 ∧ N y 18 ≤ 268 ∧ N y 18 % 2 = 0) ∨
       (N y 18 = 270 ∧ ((∃ i, fan y i) ∨ (20 ≤ N y 14 ∧ N y 14 ≤ 32 ∧ N y 14 % 2 = 0 ∧
         (N y 14 = 32 → A y = 44 ∧ B y = 584 ∧ N y 16 = 100))))) := by
  obtain ⟨y,g,l,u,t,m⟩ := fanOrDrop18 bad
  refine ⟨y,g,t,?_⟩
  have h := countEven y 18 (by decide); have b := countEven y 14 (by decide)
  by_cases d : N y 18 = 270
  · refine .inr ⟨d,?_⟩
    have n := (regularTotals g d).1; have p := (scoreFloor g).1
    rcases m with r|r|r
    · omega
    · exact .inr ⟨by omega,by omega,b,extremeRegular g d⟩
    exact .inl r
  exact .inl ⟨l,by omega,h⟩
end A25.EvenCase
