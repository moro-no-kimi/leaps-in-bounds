import LeapsInBounds.Proofs.A25.Nonneg4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j : I}

noncomputable def rich (x : Code 54) := univ.filter fun i => 20 ≤ D x i (mate x i) ∧ 28 ≤ H x i + H x (mate x i)
noncomputable def rent (x : Code 54) (i : I) := if i ∈ rich x then 7*H x i - 94 else 0
lemma richMate (g : Good x) (i : I) : mate x i ∈ rich x ↔ i ∈ rich x := by
  simp [rich,invM g,Dsymm x (mate x i) i,add_comm]
lemma richGram (g : Good x) :
    ∑ a, vec x (rich x) a ^ 2 ≤ ((rich x).card:ℤ)*((rich x).card+8:ℤ) := by
  simp only [sq,crossVec]
  have row (i : I) (hi : i ∈ rich x) : ∑ j ∈ rich x, dot x i j ≤ ((rich x).card:ℤ)+8 := by
    have hm := (richMate g i).mpr hi; have far := (mem_filter.mp hi).2.1
    have u (j : I) (_hj : j ∈ rich x) : dot x i j ≤ 1 + (if j=i then 24 else 0) - (if j=mate x i then 16 else 0) := by
      by_cases a : j=i
      · subst j; have ni : i ≠ mate x i := by intro e; rw [← e,Dself] at far; omega
        simp [dot_dist,Dself,ni]
      by_cases b : j=mate x i
      · subst j; rw [dot_dist]; split_ifs <;> omega
      simp [a,b,dotMax g (Ne.symm a)]
    exact (sum_le_sum u).trans (by simp [sum_add_distrib,sum_sub_distrib,hi,hm]; omega)
  simpa using sum_le_sum row
lemma richPay (g : Good x) (i : I) :
    4*(load x i+load x (mate x i)) ≤ 28*(score x i+score x (mate x i)) + (rent x i+rent x (mate x i)) ∧
    28*(deficit x i+deficit x (mate x i)) ≤ 84*(score x i+score x (mate x i))+3*(rent x i+rent x (mate x i)) := by
  have di := cap18 g i; have ni := deg_nn x 18 i; have bi := deg_nn x 14 i
  unfold load deficit rent
  rcases matchCases x i with ⟨r,z⟩|e
  · have u : i ∉ rich x := by simp [rich,r,Dself]
    rw [r,solo x z,ite_eq_right u]; unfold deficit tight; rw [r]; split_ifs <;> omega
  simp only [rich,mem_filter,mem_univ,true_and,e,invM g,Dsymm x (mate x i) i]
  generalize hx : mate x i = j at *
  have dj := cap18 g j; have nj := deg_nn x 18 j; have bj := deg_nn x 14 j
  have ne : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  have im : mate x j = i := by rw [← hx,invM g]
  have ti : tight x i = 0 := by simp [tight,hx,Ne.symm ne]
  have tj : tight x j = 0 := by simp [tight,im,ne]
  rw [ti,tj]
  have p := isoInfo g e; have q := isoInfo g (i:=j) (j:=i) (by rw [Dsymm]; exact e)
  rw [Dsymm x j i] at q
  rcases (show D x i j = 20 ∨ D x i j = 22 ∨ D x i j = 24 by have := lengths g i j ne; omega) with v|v|v
  · obtain ⟨a,b⟩ := p.1 v; obtain ⟨c,d⟩ := q.1 v
    have f := edge20 g v
    have := sharp20 g v
    have z : deg x 18 i+deg x 18 j ≥ 5 → 36 ≤ H x i+H x j+4*(score x i+score x j) := by omega
    clear p q b d; split_ifs <;> omega
  · have := p.2.1 v; have := q.2.1 v; have := cost22 g v; split_ifs <;> omega
  · have := p.2.2 v; have := q.2.2 v; have l := pairProjection x i j 6; rw [v] at l
    have := (debtLower g).2.1; split_ifs <;> omega

lemma richArith (n a s h : ℤ) (lo : 0 ≤ n) (hi : n ≤ 54) (b : 8*s+3*a ≤ 396) (s0 : 0 ≤ s) (s1 : s ≤ 20)
    (p : ∀ r t : ℤ, 2*r*t*h ≤ r^2*a+t^2*n*(n+8)) : 7*h-94*n+5*s ≤ 220 := by
  rcases (show n ≤ 1 ∨ n=2 ∨ (3 ≤ n ∧ n ≤ 7) ∨ (8 ≤ n ∧ n ≤ 13) ∨ (14 ≤ n ∧ n ≤ 33) ∨ 34 ≤ n by omega) with e|e|e|e|e|e
  · nlinarith only [b,s1,s0,p 1 3,mul_nonneg lo (show 0 ≤ 1-n by omega)]
  · subst n; nlinarith only [b,s0,s1,p 1 2]
  · nlinarith only [b,s1,s0,p 2 3,mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ 7-n by omega)]
  · nlinarith only [b,s1,s0,p 1 1,mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ 13-n by omega)]
  · nlinarith only [b,s1,s0,p 2 1,mul_nonneg (show 0 ≤ n-14 by omega) (show 0 ≤ 33-n by omega)]
  nlinarith only [b,s1,s0,p 3 1,mul_nonneg (show 0 ≤ n-34 by omega) (show 0 ≤ 54-n by omega)]
lemma richTotal (g : Good x) : (∑ i, rent x i) = 0 ∨ (S x ≤ 20 ∧ (∑ i, rent x i)+5*S x ≤ 220) := by
  by_cases e : (rich x).Nonempty
  · obtain ⟨v,hv⟩ := e
    obtain ⟨f,h⟩ := (mem_filter.mp hv).2
    have y := supportPay g f; have s : S x ≤ 20 := by omega
    have t := scoreEq g; norm_num at t; have := (columns54 g).1
    have u := richArith (rich x).card (A x) (S x) (∑ i ∈ rich x, H x i) (by omega)
      (by have := card_le_univ (rich x); simp at this; omega) (by omega) (noNegativeTotal g).1 s
      (fun r k => by nlinarith only [project x (rich x) r k,mul_le_mul_of_nonneg_left (richGram g) (sq_nonneg k)])
    refine .inr ⟨s,?_⟩; unfold rent
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]; unfold I at *; omega
  left; simp [rent,not_nonempty_iff_eq_empty.mp e]

theorem load224 (g : Good x) : (∑ i, load x i) ≤ 224 ∧ 174 ≤ N x 18 ∧
    (270-N x 18 ≤ 3*S x ∨ (S x ≤ 20 ∧ 198 ≤ N x 18)) := by
  have a := sum_le_sum (s:=univ) (fun i _ => (richPay g i).1)
  have b := sum_le_sum (s:=univ) (fun i _ => (richPay g i).2)
  rw [← mul_sum,pairSum g,sum_add_distrib,← mul_sum,pairSum g,pairSum g] at a
  rw [← mul_sum,pairSum g,sum_add_distrib,← mul_sum,← mul_sum,pairSum g,pairSum g] at b
  simp only [deficit,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at b
  have l := richTotal g; have s := (scoreFloor g).1; have e := countEven x 18 (by decide)
  unfold N at e ⊢; unfold S at s l ⊢; unfold I at *; omega
end A25.EvenCase