import LeapsInBounds.Proofs.A25.PairTrace4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma charge22 (b c w l : ℤ) (bc : 0 ≤ b) (cl : 0 ≤ c) (cu : c ≤ 2) (h : b+2*c ≤ 11)
    (linkB : l ≤ c) (zero : b=0 → l=0) (small : w ≤ 3*b*(b-1))
    (p : 4*w+25*((0+b)%2) ≤ b^2+24*b-6*0*b+25*0^2)
    (q : 4*w+25*((1+b)%2) ≤ b^2+24*b-6*1*b+25*1^2)
    (a : 4*w+16*l+25*((3+1+c+b)%2) ≤ 25*3^2+145+c^2+34*c+b^2+34*b-110*3-14*3*c-6*3*b+2*c*b)
    (z : 4*w+16*l+25*((4+1+c+b)%2) ≤ 25*4^2+145+c^2+34*c+b^2+34*b-110*4-14*4*c-6*4*b+2*c*b) :
    12*l+3*w ≤ 22*b ∧ 12*l+3*w ≤ 15*b+3*b^2 := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;>
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem triangle22 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) (a : A x+4*parityCount x ≤ 104) :
    cyc (gap x) (gap x) (gap x) ≤ 22*N x 14 := by
  apply (incidenceUpper g d).trans; unfold N; rw [mul_sum]; apply sum_le_sum; intro i _
  have y := classLower x i; rw [(regular54 g d i).2.2.2] at y
  obtain ⟨l,z⟩ := linkCap x c i
  have h := (regular54 g d i).1
  exact (charge22 _ _ _ _ (deg_nn x 14 i) (deg_nn x 16 i) (c i) (by omega) l z (gapSmall g d i)
    (gapSOS g i 0) (gapSOS g i 1) (shellSOS g h 3) (shellSOS g h 4)).1

lemma classSpread (g : Good x) :
    20*(25-parityCount x)^2+4*parityCount x^2+4*A x-500+16*parityCount x ≤
    10*B x+4*(spreadSum x-54*A x)+A x^2 := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => doubleBlock x a b))
  simp only [sum_add_distrib,blockSum g,sumResid g] at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold A at h; unfold parityCount A; linarith only [h]
lemma parity104 (g : Good x) (t : B x ≤ 648) : 9 ≤ parityCount x := by
  obtain ⟨_,_,y⟩ := parityGrid g; unfold missing at y
  by_contra! bad; nlinarith only [bad,t,y,sq_nonneg (parityCount x-8)]
theorem exclude24 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) (n : N x 14=24) (m : N x 16=104) : False := by
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  have a : A x = 44 := by omega
  have b : B x = 648 := by omega
  have l := parityGrid g; have r := parity104 g (by omega)
  have k : parityCount x=11 := by omega
  have w := triangle21 g d c (by omega)
  have v := highSpread g (by omega)
  have h : missing x=64 := by unfold missing; rw [b,k]; decide
  have u := pairTrace g (by omega) 14 (by omega) (by omega)
  rw [k,h] at u; rw [a] at v; have := cubicIdentity g; omega

theorem exclude22 (g : Good x) (d : N x 18=270) (c : ∀ i, deg x 16 i ≤ 2) (n : N x 14=22) (m : N x 16=104) : False := by
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  have a : A x = 52 := by omega
  have b : B x = 640 := by omega
  have l := parityGrid g; have r := parity104 g (by omega)
  have v := classSpread g; rw [a] at v; have z := cubicIdentity g
  rcases (show parityCount x=9 ∨ parityCount x=13 by omega) with k|k
  · have w := triangle21 g d c (by omega)
    have h : missing x=16 := by unfold missing; rw [b,k]; decide
    have u := nearTrace g (by omega) 16 (by omega) (by omega)
    rw [k,h] at u; rw [k] at v; omega
  have w := triangle22 g d c (by omega)
  have h : missing x=64 := by unfold missing; rw [b,k]; decide
  have u := pairTrace g (by omega) 13 (by omega) (by omega)
  rw [k,h] at u; rw [k] at v; omega

theorem twoPairs (g : Good x) (d : N x 18=270) (s : sparse x) :
    A x=36 ∧ parityCount x=9 ∧ ((N x 14=30 ∧ N x 16=102 ∧ B x=624 ∧ missing x=0) ∨
      (N x 14=26 ∧ N x 16=104 ∧ B x=656 ∧ missing x=32)) := by
  have v := onlyFive g d s
  have p := exclude28 g d s.1; have u := exclude24 g d s.1; have y := exclude22 g d s.1
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  have m : (N x 14=30 ∧ N x 16=102) ∨ (N x 14=26 ∧ N x 16=104) := by
    rcases v with ⟨a,b⟩|h|⟨a,b⟩|⟨a,b⟩|h
    · exact (p a b).elim
    · exact .inl h
    · exact (y a b).elim
    · exact (u a b).elim
    exact .inr h
  have a : A x=36 := by omega
  obtain ⟨l,r,t⟩ := parityGrid g
  unfold missing at t ⊢
  have k : parityCount x=9 := by
    have h : 8 ≤ parityCount x := by
      have z : B x ≤ 656 := by omega
      nlinarith only [t,z,sq_nonneg (parityCount x-7)]
    omega
  rw [k]; omega

end A25.EvenCase