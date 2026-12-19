import LeapsInBounds.Proofs.A25.MustFar4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma lastPay (g : Good x) (e : D x i j = 24) : 8*S x+12*(H x i+H x j) ≤ 304 := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => small_pair54 x a b))
  have l := sum_le_sum (s:=univ) (fun a _ => supportCell x i j a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sizeZ] at l
  have u := energy_eq g; norm_num at u; unfold energy at u
  have s := scoreEq g; norm_num at s; unfold A at s; unfold H
  nlinarith only [e,l,h,u,s,sq_nonneg ((∑ a, ev x a)-11)]

lemma lastToll (g : Good x) (e : D x i j = 24) (w : ℤ) (dw : w=2 ∨ (w=1 ∧ 15 ≤ S x)) :
    deg x 14 i+deg x 14 j ≤ w*(S x-score x i-score x j) := by
  have rev : D x j i = 24 := by rw [Dsymm,e]
  have mi := matchEq g (i:=i) (j:=j) (by omega)
  have mj := matchEq g (i:=j) (j:=i) (by omega)
  have n : i ≠ j := by rintro rfl;rw [Dself] at e;omega
  let tax (v : I) := E x 14 i v+E x 14 j v
  let f (v : I) := score x v - (if i=v then score x i else 0) - (if j=v then score x j else 0)
  have bound (v : I) : tax v ≤ 1 := by
    have := perimeter x i j v;unfold tax E;split_ifs <;> omega
  have cell (v : I) (_ : v ∈ univ) : tax v + tax (mate x v) ≤ w*(f v + f (mate x v)) := by
    by_cases a : i=v
    · subst v;simp [mi,tax,f,E,Dself,e,rev,n,Ne.symm n]
    by_cases b : j=v
    · subst v;simp [mj,tax,f,E,Dself,e,rev,n,Ne.symm n]
    have hv := invM g v
    have c : i≠mate x v := by intro h;rw [← h,mi] at hv;exact b hv
    have d : j≠mate x v := by intro h;rw [← h,mj] at hv;exact a hv
    simp only [f,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d,sub_zero]
    rcases matchCases x v with ⟨r,z⟩|p
    · rw [r,solo x z]
      have t : tax v ≤ deg x 14 v := by
        have y := sum_le_sum_of_subset_of_nonneg (f:=E x 14 v) (subset_univ ({i,j} : Finset I))
          (fun k _ _ => show 0 ≤ E x 14 v k by unfold E;split <;> decide)
        unfold tax;rw [Esymm x 14 i v,Esymm x 14 j v];simpa [n,deg] using y
      have := defPos4 g v;have := deg_nn x 14 v
      rcases dw with h|⟨h,_⟩ <;> rw [h] <;> omega
    have l := positiveFar g p;have := bound v;have := bound (mate x v)
    rcases dw with h|⟨h,s⟩
    · rw [h];omega
    rw [h];by_contra! bad;have := unitLimits g p (by omega);omega
  have r := sum_le_sum cell
  rw [← mul_sum,pairSum g,pairSum g] at r
  simp only [tax,f,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at r
  unfold deg S;linarith only [r]

theorem noLast (g : Good x) (i j : I) : D x i j ≠ 24 := by
  intro e
  have a := (isoInfo g (i:=i) (j:=j) (by omega)).2.2 e
  have b := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm];omega)).2.2 (by rw [Dsymm,e])
  norm_num at a b
  by_cases s : 15 ≤ S x
  · have := lastToll g e 1 (.inr ⟨rfl,s⟩);have := lastPay g e;have := (scoreFloor g).1;omega
  have := lastToll g e 2 (.inl rfl);have := (debtLower g).2.1
  have p := pairProjection x i j 5;rw [e] at p;norm_num at p;omega

end A25.EvenCase