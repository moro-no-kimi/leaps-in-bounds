import LeapsInBounds.Proofs.A25.ShieldLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma spokeExtra (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F)
    (b : (bank x a u).card ≤ 28) : 20+2*deg x 14 i ≤ N x 14 := by
  have y (v : I) (hv : v ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ F, (E x 18 v j+E x 14 v j) := by
    have h := mem_compl.mp hv
    have t := spokeLine g hu p v
    rw [ite_eq_right (show v≠i by rintro rfl;exact h p.here),ite_eq_right (show v∉F from fun z => h (p.side z)),ite_eq_right h] at t
    exact oddToken g F v _ t (gapNN g v i)
  have l := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at l
  have r (j : I) (hj : j ∈ F) : (∑ v ∈ (bank x a u)ᶜ, (E x 18 v j+E x 14 v j)) ≤ 4+exit14 x a u j := by
    have t (k : ℤ) : (∑ v ∈ bank x a u, E x k j v)+(∑ v ∈ (bank x a u)ᶜ, E x k j v)=deg x k j := sum_add_sum_compl _ _
    have h := single_le_sum (f:=E x 18 j) (fun v _ => eNonneg x 18 j v) p.here
    rw [Esymm x 18 j i,E,ite_eq_left (spokeTip g hu p j hj)] at h
    rw [sum_congr rfl (fun v _ => by rw [Esymm x 18 v j,Esymm x 14 v j]),sum_add_distrib]
    have := sum_nonneg (s:=bank x a u) fun v _ => eNonneg x 14 j v
    have c := t 14;have d := t 18;have w := cap18 g j;unfold exit14;linarith! only [h,d,w]
  have o := l.trans (sum_le_sum r);rw [sum_add_distrib,sum_const,nsmul_eq_mul,p.m] at o
  have t (j : I) (_ : j ∈ F) : 2*exit14 x a u j ≤ offCost x a u j := by
    unfold offCost;have := (exitPos x a u j).2;omega
  have c : ∑ j ∈ bank x a u, E x 14 i j=0 := by
    apply sum_eq_zero;intro j hj;unfold E;rw [ite_eq_right];intro e
    have n : j≠i := by rintro rfl;rw [Dself] at e;omega
    have z : j∉F := by intro f;have := spokeTip g hu p j f;omega
    have d := spokeLine g hu p j
    rw [ite_eq_right n,ite_eq_right z,ite_eq_left hj,gap,ite_eq_right n,Dsymm,e] at d
    have := sum_nonneg (s:=F) fun v _ => gapNN g j v;omega
  have ce : exit14 x a u i=deg x 14 i := by
    have l := sum_add_sum_compl (bank x a u) (E x 14 i);rw [c,zero_add] at l;exact l
  have e := (sum_le_sum_of_subset_of_nonneg (insert_subset p.here p.side) (fun v _ _ => offNN x a u v)).trans (offBound x a u)
  rw [sum_insert p.n,offCost,ce] at e
  have q := sum_le_sum t;rw [← mul_sum] at q;omega

lemma blockedSpoke (g : Good x) (hi : i ∈ bank x a u) (h : blocked x a u i) (d : deg x 18 i=4) :
    Spoke x a u i (shell x i 18) := by
  refine ⟨?_,?_,hi,?_,blindNorm g d (blindTip hi h)⟩
  · simp [shell,Dself]
  · have := shell_card x i 18;omega
  · intro j hj;by_contra t;have := (mem_filter.mp hj).2;have := h j t;omega

lemma blockedRate (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (hi : i ∈ bank x a u) (h : blocked x a u i) (d : deg x 18 i=4) :
    35 ≤ N x 14+parityCount x := by
  have t := spokeExtra g hu (blockedSpoke g hi h d) m.le
  have z (r : ℤ) (p : 20 ≤ r) : deg x r i=0 := by
    apply sum_eq_zero;intro j _;unfold E;have := fourShort g d.ge j;split <;> omega
  have l := signedUpper4 x i
  rw [flatGrid g,rowH g,blindFour g d (blindTip hi h),d,z 20 (by decide),z 22 (by decide),z 24 (by decide)] at l
  norm_num at l;omega

end A25.EvenCase
