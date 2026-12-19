import LeapsInBounds.Proofs.A25.SpokeTip4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
noncomputable def jointFee (x : Code 54) (i : I) := score x i+score x (mate x i)
lemma jointFree (g : Good x) (i : I) : 0 ≤ jointFee x i := noDebt g i
lemma jointFeeSum (g : Good x) : ∑ i, jointFee x i = 2*S x := pairSum g (score x)
lemma jointFeeSolo (z : ∀ v, D x i v<20) : jointFee x i=2*(3*deficit x i+deg x 14 i) := by
  rcases matchCases x i with ⟨h,_⟩|h
  · rw [jointFee,h,solo x z,two_mul]
  exact (not_lt.mpr h (z _)).elim
lemma blindCap (g : Good x) (y : blind x i a=1) : deg x 18 i ≤ 4 := by
  have := cap18 g i
  by_contra! bad
  have d : deg x 18 i=5 := by omega
  unfold blind at y;split at y
  · rename_i l;rcases sat18 g d a with e|e <;> rcases Xpm x i a with r|r <;> norm_num [d,r,e] at l
  omega
lemma oddToken (g : Good x) (L : Finset I) (i : I) (r₀ : ℤ) (c : 2*r₀+(∑ j ∈ L, gap x i j)=3) (hr : 0 ≤ r₀) :
    1 ≤ ∑ j ∈ L, (E x 18 i j+E x 14 i j) := by
  have r (j : I) (hj : j ∈ L) : gap x i j=3*E x 18 i j+2*E x 16 i j+E x 14 i j := by
    have q := single_le_sum (f:=gap x i) (fun k _ => gapNN g i k) hj
    by_cases n : i=j
    · subst j;norm_num [Dself,E,gap]
    have h := lengths g i j n
    have e : D x i j=12 ∨ D x i j=14 ∨ D x i j=16 ∨ D x i j=18 := by unfold gap at q c;rw [ite_eq_right n] at q;omega
    rcases e with t|t|t|t <;> norm_num [E,t,gap,n]
  rw [sum_congr rfl r,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at c
  have := sum_nonneg (s:=L) fun j _ => eNonneg x 18 i j
  have := sum_nonneg (s:=L) fun j _ => eNonneg x 14 i j
  rw [sum_add_distrib];omega

lemma spokeCost (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F)
    (b : (bank x a u).card ≤ 32) : 18 ≤ ∑ k ∈ insert i F, jointFee x k := by
  have y (v : I) (hv : v ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ F, (E x 18 v j+E x 14 v j) := by
    have h := mem_compl.mp hv
    have t := spokeLine g hu p v
    rw [ite_eq_right (show v≠i by rintro rfl;exact h p.here),ite_eq_right (show v∉F from fun z => h (p.side z)),ite_eq_right h] at t
    exact oddToken g F v _ t (gapNN g v i)
  have l := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at l
  have r (j : I) (hj : j ∈ F) : (∑ v ∈ (bank x a u)ᶜ, (E x 18 v j+E x 14 v j)) ≤ 4+deg x 14 j := by
    have t (k : ℤ) : (∑ v ∈ bank x a u, E x k j v)+(∑ v ∈ (bank x a u)ᶜ, E x k j v)=deg x k j := sum_add_sum_compl _ _
    have h := single_le_sum (f:=E x 18 j) (fun v _ => eNonneg x 18 j v) p.here
    rw [Esymm x 18 j i,E,ite_eq_left (spokeTip g hu p j hj)] at h
    rw [sum_congr rfl (fun v _ => by rw [Esymm x 18 v j,Esymm x 14 v j]),sum_add_distrib]
    have := sum_nonneg (s:=bank x a u) fun v _ => eNonneg x 14 j v
    have c := t 14;have d := t 18;have w := cap18 g j;linarith! only [this,h,c,d,w]
  have o := l.trans (sum_le_sum r);rw [sum_add_distrib,sum_const,nsmul_eq_mul,p.m] at o
  have k (j : I) (hj : j ∈ F) : 2*deg x 14 j ≤ jointFee x j := by
    rw [jointFeeSolo (spokeSolo g hu p j (mem_insert_of_mem hj))];have := defPos4 g j;omega
  have q := sum_le_sum k;rw [← mul_sum] at q
  have e (v : I) (n : v ∉ bank x a u) : D x i v < 18 := by
    have t := spokeLine g hu p v
    have ne : i≠v := by rintro rfl;exact n p.here
    rw [ite_eq_right (Ne.symm ne),ite_eq_right (show v∉F from fun z => n (p.side z)),ite_eq_right n,gapRev x v i,gap,ite_eq_right ne] at t
    have := sum_nonneg (s:=F) fun j _ => gapNN g v j;omega
  have := blindCap g (blindTip p.here e);have := deg_nn x 14 i
  rw [sum_insert p.n,jointFeeSolo (spokeSolo g hu p i (mem_insert_self _ _))];unfold deficit;omega

end A25.EvenCase