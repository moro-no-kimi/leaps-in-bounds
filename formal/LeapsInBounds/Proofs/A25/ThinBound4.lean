import LeapsInBounds.Proofs.A25.ThinSet4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma thinSet.bisect (g : Good x) (p : thinSet x a b F f W) (hi : i ∈ F) (h : F.card=5) :
    ∃ c, vec x (F.erase i) c=0 := by
  let B := F.erase i
  have sz : B.card=4 := by rw [show B=F.erase i from rfl,card_erase_of_mem hi,h]
  by_contra! n
  have r (c : J) : 4+(if c=a then (12:ℤ) else 0)+(if c=b then 12 else 0) ≤ vec x B c ^2 := by
    by_cases y : c=a ∨ c=b
    · have l (v : I) (hv : v ∈ B) : X x v c=X x i c := by
        have e := p.fixed v (mem_of_mem_erase hv) i hi;rcases y with t|t <;> rw [t] <;> tauto
      unfold vec;rw [sum_congr rfl l,sum_const,nsmul_eq_mul,mul_pow,Xsq,sz]
      rcases y with t|t
      · rw [t,ite_eq_left rfl,ite_eq_right p.ne.symm];decide
      rw [t,ite_eq_right p.ne,ite_eq_left rfl];decide
    push Not at y;rw [ite_eq_right y.1,ite_eq_right y.2]
    have v : vec x B c≠0 := n c;have w := vecParity x B c;rw [sz] at w
    rcases (show vec x B c ≤ -2 ∨ 2 ≤ vec x B c by omega) with m|m <;> nlinarith only [m]
  have e := sum_le_sum (s:=univ) fun c _ => r c
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_ite_eq',mem_univ,ite_true] at e
  have v := vecBound g B;rw [sz] at v;omega

lemma thinSet.halfLe (g : Good x) (p : thinSet x a b F f W) (hi : i ∈ F) : 2*f i ≤ W := by
  have t := p.small
  have m := p.wt
  by_cases z : F.card=5
  · obtain ⟨c,r⟩ := p.bisect g hi z
    let T := F.filter fun v => X x v c≠X x i c
    have n : T.card=2 := by
      have e (v : I) : 2*(if X x v c≠X x i c then (1:ℤ) else 0)=1-X x i c*X x v c := by
        rcases Xpm x v c with l|l <;> rcases Xpm x i c with y|y <;> rw [l,y] <;> decide
      have h := sum_congr (s₁:=F) rfl fun v _ => e v
      rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
        ← add_sum_erase _ _ hi] at h
      unfold vec at r;rw [r,add_zero,← sq,Xsq,z] at h;change 2*((T.card:ℤ)*1)=_ at h;omega
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<T.card by omega)
    obtain ⟨mj,q⟩ := mem_filter.mp hj
    have s : T=F.filter (fun v => X x v c=X x j c) := by
      ext v;simp only [T,mem_filter];apply and_congr_right;intro _;have := Xpm x i c;have := Xpm x j c;have := Xpm x v c;omega
    have y : (∑ v ∈ T, f v)=W := by rw [s];exact p.split c mj hi q
    have l (v : I) (hv : v ∈ T) : f i+f v ≤ W := by
      obtain ⟨mv,d⟩ := mem_filter.mp hv
      exact p.pair g hi mv (by intro e;subst v;contradiction)
    have u := sum_le_sum l;rw [sum_add_distrib,y,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,n] at u;omega
  have v (j : I) (hj : j ∈ F.erase i) : f j ≤ W-f i := by have := p.pair g (mem_of_mem_erase hj) hi (mem_erase.mp hj).1;omega
  have e := sum_le_sum v
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi] at e
  rw [← add_sum_erase _ _ hi] at m
  have y := mul_le_mul_of_nonneg_right (show ((F.card-1:ℕ):ℤ) ≤ 3 by omega) (sub_nonneg.mpr (p.range i hi).2.le)
  omega

end A25.EvenCase