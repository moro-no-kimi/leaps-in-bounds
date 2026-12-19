import LeapsInBounds.Proofs.A25.Nine4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma twoClean (x : Code 54) (c : ∀ i, deg x 16 i ≤ 2) (n : N x 14 ≤ 30) (m : 102 ≤ N x 16) :
    ∃ i j k, j ≠ k ∧ deg x 14 i = 0 ∧ shell x i 16 = {j,k} := by
  obtain ⟨i,u,v⟩ : ∃ i, deg x 14 i=0 ∧ deg x 16 i=2 := by
    by_contra! bad
    have f (i : I) : deg x 16 i ≤ 1+deg x 14 i := by
      have := bad i; have := c i; have := deg_nn x 14 i; omega
    have h := sum_le_sum (s:=univ) (fun i _ => f i)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
    unfold N at *; unfold I at *; omega
  obtain ⟨j,k,y,t⟩ := card_eq_two.mp (show (shell x i 16).card=2 by have := shell_card x i 16; omega)
  exact ⟨i,j,k,y,u,t⟩
/-- No way to switch the 16 balanced columns consistently with a clean two-neighbor row. -/
theorem excludeThirty102 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2)
    (a : A x=36) (l : parityCount x=9) (n : N x 14=30) (e : N x 16=102) (b : B x=624) (m : missing x=0) : False := by
  have t := triangle21 g d c (by omega)
  have u := cubicIdentity g
  have w := (burnBound g m a l).trans (burnTotal g a l b)
  have sy (i j : J) : tint x i j=tint x j i := by unfold tint; rw [liftRev]
  have di (i : J) (_ : i ∈ quiet x) : tint x i i=1 := by norm_num [tint,liftR,resid,diagU,tdiag]
  obtain ⟨r,hr,s⟩ := smallAnchor _ (quietSize x l) _ sy (quietPM g m) di (by omega)
  obtain ⟨i,j,k,p,q,z⟩ := twoClean x c n.le e.ge
  have := weakTone g d i j k p q z m a l r hr; omega

theorem solePair (g : Good x) (d : N x 18=270) (s : sparse x) :
    A x=36 ∧ parityCount x=9 ∧ N x 14=26 ∧ N x 16=104 ∧ B x=656 ∧ missing x=32 := by
  obtain ⟨a,l,u⟩ := twoPairs g d s
  refine ⟨a,l,?_⟩
  rcases u with ⟨n,e,b,m⟩|v
  · exact (excludeThirty102 g d s.1 a l n e b m).elim
  exact v

end A25.EvenCase