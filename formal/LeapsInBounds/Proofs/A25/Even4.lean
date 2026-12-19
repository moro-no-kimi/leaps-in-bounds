import LeapsInBounds.Proofs.A25.Match4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
abbrev I := Fin 54
variable {x : Code 54} {i j : I}

noncomputable def high (x : Code 54) := univ.filter fun i => 20 ≤ D x i (mate x i) ∧ 20 ≤ H x i + H x (mate x i)
noncomputable def bonus (x : Code 54) (i : I) := if i ∈ high x then 14*H x i - 136 else 0
noncomputable def allowance (x : Code 54) (i : I) := 56*score x i + bonus x i
noncomputable def tight (x : Code 54) (i : I) : ℤ := if mate x i = i ∧ deg x 18 i = 5 then (if deg x 14 i = 0 then 2 else if deg x 14 i = 1 then 1 else 0) else 0
noncomputable def load (x : Code 54) (i : I) := 5 + deg x 18 i - 5*tight x i
lemma highMate (g : Good x) (i : I) : mate x i ∈ high x ↔ i ∈ high x := by
  simp [high,invM g,Dsymm x (mate x i) i,add_comm]
lemma pay (g : Good x) (i : I) :
    8*(load x i+load x (mate x i)) ≤ allowance x i + allowance x (mate x i) ∧
    56*(deficit x i+deficit x (mate x i)) ≤ 3*(allowance x i + allowance x (mate x i)) := by
  have di := cap18 g i; have ni := deg_nn x 18 i; have bi := deg_nn x 14 i
  unfold load allowance deficit bonus
  rcases matchCases x i with ⟨r,z⟩|e
  · have u : i ∉ high x := by simp [high,r,Dself]
    rw [r,solo x z,ite_eq_right u]; unfold deficit tight; rw [r]; split_ifs <;> omega
  simp only [high,mem_filter,mem_univ,true_and,e,invM g,Dsymm x (mate x i) i]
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
    have w : deg x 18 i + deg x 18 j = 5 → 32 - 4*(deg x 14 i+deg x 14 j) ≤ H x i + H x j := by omega
    have t : deg x 18 i + deg x 18 j = 6 → 52 - 4*(deg x 14 i+deg x 14 j) ≤ H x i + H x j := by omega
    clear p q b d; split_ifs <;> omega
  · have := p.2.1 v; have := q.2.1 v; have := cost22 g v; split_ifs <;> omega
  · have := p.2.2 v; have := q.2.2 v; split_ifs <;> omega

lemma highGram (g : Good x) :
    ∑ a, vec x (high x) a ^ 2 ≤ ((high x).card:ℤ)*((high x).card+8:ℤ) := by
  simp only [sq,crossVec]
  have row (i : I) (hi : i ∈ high x) : ∑ j ∈ high x, dot x i j ≤ ((high x).card:ℤ)+8 := by
    have hm := (highMate g i).mpr hi; have far := (mem_filter.mp hi).2.1
    have u (j : I) (_hj : j ∈ high x) : dot x i j ≤ 1 + (if j=i then 24 else 0) - (if j=mate x i then 16 else 0) := by
      by_cases a : j=i
      · subst j; have ni : i ≠ mate x i := by intro e; rw [← e,Dself] at far; omega
        simp [dot_dist,Dself,ni]
      by_cases b : j=mate x i
      · subst j; rw [dot_dist]; split_ifs <;> omega
      simp [a,b,dotMax g (Ne.symm a)]
    exact (sum_le_sum u).trans (by simp [sum_add_distrib,sum_sub_distrib,hi,hm]; omega)
  simpa using sum_le_sum row
lemma project (x : Code 54) (T : Finset I) (r t : ℤ) :
    2*r*t*(∑ i ∈ T, H x i) ≤ r^2*A x + t^2*(∑ a, vec x T a ^ 2) := by
  have eq : ∑ i ∈ T, H x i = ∑ a, vec x T a * s x a := by
    unfold H vec; rw [sum_comm]; simp only [sum_mul]
  have u := sum_nonneg (s:=univ) (fun a _ => show 0 ≤ t^2*vec x T a ^ 2 -
      2*r*t*(vec x T a*s x a) + r^2*s x a^2 by nlinarith only [sq_nonneg (t*vec x T a-r*s x a)])
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at u
  rw [eq]; unfold A; linarith
lemma complement (g : Good x) :
    2*(∑ i ∈ high x, H x i) ≤ 3*A x + (54-(high x).card:ℤ)*(78-(high x).card:ℤ) := by
  have e : ∑ i, H x i = A x := by
    unfold H A; rw [sum_comm]; simp only [← sum_mul,sq,s]
  have q := project x (high x)ᶜ (-1) 1
  have c := vecBound g (high x)ᶜ
  have f := sum_add_sum_compl (high x) (H x)
  rw [e] at f
  have u : ((high x).card:ℤ)+((high x)ᶜ.card:ℤ) = 54 := by
    rw [← Nat.cast_add,card_add_card_compl]; rfl
  have h : ((high x)ᶜ.card:ℤ) = 54-(high x).card := by omega
  rw [h] at c; nlinarith only [q,c,f]

lemma scalar (n a b h : ℤ) (lo : 0 ≤ n) (hi : n ≤ 54) (b1 : 576 ≤ b) (b2 : 800 ≤ b+5*a)
    (u : 4*h ≤ a + 4*(n*(n+8))) (v : 2*h ≤ a+n*(n+8))
    (w : 6*h ≤ 9*a+n*(n+8)) (z : 2*h ≤ 3*a+(54-n)*(78-n)) :
    7*(972-b-3*a)+14*h-136*n ≤ 1996 := by
  rcases (show n ≤ 2 ∨ (3 ≤ n ∧ n ≤ 8) ∨ (9 ≤ n ∧ n ≤ 38) ∨ 39 ≤ n by omega) with c|c|c|c
  · nlinarith only [lo,b1,b2,u,mul_nonneg lo (show 0 ≤ 2-n by omega),c]
  · nlinarith only [c.1,c.2,b1,b2,v,mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ 8-n by omega)]
  · nlinarith only [c.1,c.2,b1,w,mul_nonneg (show 0 ≤ n-9 by omega) (show 0 ≤ 38-n by omega)]
  · nlinarith only [c,hi,b1,z,mul_nonneg (show 0 ≤ n-39 by omega) (show 0 ≤ 54-n by omega)]
lemma totalAllowance (g : Good x) : ∑ i, allowance x i ≤ 1996 := by
  have hg := highGram g
  have h1 := project x (high x) 1 2; have h2 := project x (high x) 1 1
  have h3 := project x (high x) 3 1
  have sl := scalar (high x).card (A x) (B x) _ (by omega)
    (by have := card_le_univ (high x); simp at this; omega) (columns54 g).1 (columns54 g).2
    (by nlinarith only [hg,h1]) (by nlinarith only [hg,h2]) (by nlinarith only [hg,h3]) (complement g)
  have e := scoreEq g; norm_num at e
  unfold allowance bonus; rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold S at e; linarith only [e,sl]

theorem saturatedLoad (g : Good x) : (∑ i, load x i) ≤ 249 ∧ 164 ≤ N x 18 := by
  have a := sum_le_sum (s:=univ) (fun i _ => (pay g i).1)
  have b := sum_le_sum (s:=univ) (fun i _ => (pay g i).2)
  rw [← mul_sum,pairSum g,pairSum g] at a
  rw [← mul_sum,← mul_sum,pairSum g,pairSum g] at b
  simp only [deficit,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at b
  have := totalAllowance g; unfold N; unfold I at *; omega
end A25.EvenCase