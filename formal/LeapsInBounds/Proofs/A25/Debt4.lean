import LeapsInBounds.Proofs.A25.FarStar4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j : I}

lemma sharpPay (g : Good x) (i : I) (neg : score x i+score x (mate x i)<0) :
    20 ≤ D x i (mate x i) ∧ 36 ≤ 4*(score x i+score x (mate x i))+H x i+H x (mate x i) := by
  rcases matchCases x i with ⟨h,z⟩|e
  · rw [h,solo x z] at neg; unfold deficit at neg; have := cap18 g i; have := deg_nn x 14 i; omega
  refine ⟨e,?_⟩
  generalize hx : mate x i = j at *
  have ni : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  have p := isoInfo g e; have q := isoInfo g (i:=j) (j:=i) (by rw [Dsymm]; exact e)
  rw [Dsymm x j i] at q
  have := deg_nn x 14 i; have := deg_nn x 14 j
  rcases (show D x i j = 20 ∨ D x i j = 22 ∨ D x i j = 24 by have := lengths g i j ni; omega) with v|v|v
  · have := edge20 g v; have := sharp20 g v; obtain ⟨a,b⟩ := p.1 v; obtain ⟨c,d⟩ := q.1 v; omega
  · have := p.2.1 v; have := q.2.1 v; omega
  · have := p.2.2 v; have := q.2.2 v; omega

noncomputable def debt (x : Code 54) := univ.filter fun i => 20 ≤ D x i (mate x i) ∧ score x i + score x (mate x i) < 0
lemma debtMate (g : Good x) (i : I) : mate x i ∈ debt x ↔ i ∈ debt x := by
  simp [debt,invM g,Dsymm x (mate x i) i,add_comm]
lemma debtGram (g : Good x) :
    ∑ a, vec x (debt x) a ^ 2 ≤ ((debt x).card:ℤ)*((debt x).card+8:ℤ) := by
  simp only [sq,crossVec]
  have row (i : I) (hi : i ∈ debt x) : ∑ j ∈ debt x, dot x i j ≤ ((debt x).card:ℤ)+8 := by
    have hm := (debtMate g i).mpr hi; have far := (mem_filter.mp hi).2.1
    have u (j : I) (_hj : j ∈ debt x) : dot x i j ≤ 1 + (if j=i then 24 else 0) - (if j=mate x i then 16 else 0) := by
      by_cases a : j=i
      · subst j; have ni : i ≠ mate x i := by intro e; rw [← e,Dself] at far; omega
        simp [dot_dist,Dself,ni]
      by_cases b : j=mate x i
      · subst j; rw [dot_dist]; split_ifs <;> omega
      simp [a,b,dotMax g (Ne.symm a)]
    exact (sum_le_sum u).trans (by simp [sum_add_distrib,sum_sub_distrib,hi,hm]; omega)
  simpa using sum_le_sum row

lemma debtProjection (g : Good x) (r t : ℤ) :
    2*r*t*(∑ i ∈ debt x, H x i) ≤ r^2*A x+t^2*((debt x).card:ℤ)*((debt x).card+8:ℤ) := by
  nlinarith only [project x (debt x) r t,mul_le_mul_of_nonneg_left (debtGram g) (sq_nonneg t)]
lemma debtTotal (g : Good x) :
    18*((debt x).card:ℤ) ≤ 4*S x + (∑ i ∈ debt x, H x i) ∧
    20*((debt x).card:ℤ) ≤ ∑ i ∈ debt x, H x i := by
  let f (i : I) := if i ∈ debt x then H x i else 0
  let w (i : I) : ℤ := if i ∈ debt x then 1 else 0
  have a (i : I) : 18*(w i + w (mate x i)) ≤ 4*(score x i+score x (mate x i)) + (f i+f (mate x i)) ∧
      20*(w i+w (mate x i)) ≤ f i+f (mate x i) := by
    unfold w f; simp only [debtMate g]
    by_cases h : i ∈ debt x
    · have p := (mem_filter.mp h).2.2; have := sharpPay g i p; simp only [h,ite_true]; omega
    have l : 0 ≤ score x i+score x (mate x i) := by
      by_contra! bad; exact h (mem_filter.mpr ⟨mem_univ _,(sharpPay g i bad).1,bad⟩)
    simp only [h,ite_false]; omega
  have z := sum_le_sum (s:=univ) (fun i _ => (a i).1)
  have y := sum_le_sum (s:=univ) (fun i _ => (a i).2)
  rw [← mul_sum,sum_add_distrib (f:=fun i => 4*(score x i+score x (mate x i))),← mul_sum,pairSum g,pairSum g,pairSum g] at z
  rw [← mul_sum,pairSum g,pairSum g] at y
  have sw : ∑ i, w i = ((debt x).card:ℤ) := by simp [w]
  have sf : ∑ i, f i = ∑ i ∈ debt x, H x i := by simp [f]
  rw [sw,sf] at z y; unfold S; omega

lemma supportCell (x : Code 54) (i j : I) (a : J) :
    4*ev x a + 4*(X x i a * s x a + X x j a * s x a) ≤ s x a ^ 2 + 16*Z x i j a := by
  have l : 4*ev x a ≤ (s x a-2*U x i j a)^2 := by
    have q : U x i j a % 2 = 0 := by unfold U; have := Xpm x i a; have := Xpm x j a; omega
    rcases Int.emod_two_eq_zero_or_one (ones x a) with p|p
    · rw [ev,p]; norm_num; apply sq_ge_four_of_two_mod_four; rw [s_eq]; omega
    simp [ev,p,sq_nonneg]
  unfold U X at l; unfold X Z; cases h : x i a <;> cases k : x j a <;>
    rw [h,k] at l <;> norm_num [sg,bit] at l ⊢ <;> nlinarith only [l]
lemma supportPay (g : Good x) (e : 20 ≤ D x i j) : 8*S x+12*(H x i+H x j) ≤ 496 := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => small_pair54 x a b))
  have l := sum_le_sum (s:=univ) (fun a _ => supportCell x i j a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sizeZ] at l
  have u := energy_eq g; norm_num at u; unfold energy at u
  have s := scoreEq g; norm_num at s; unfold A at s; unfold H
  nlinarith only [e,l,h,u,s,sq_nonneg ((∑ a, ev x a)-11)]
end A25.EvenCase