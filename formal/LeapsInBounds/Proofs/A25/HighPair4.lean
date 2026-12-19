import LeapsInBounds.Proofs.A25.SwitchResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma normCap54 (g : Good x) : A x+4*parityCount x ≤ 185 := by
  have h := scoreEq g; norm_num at h
  have l := (parityGrid g).2.2; unfold missing at l
  nlinarith only [l,h,(noNegativeTotal g).1,sq_nonneg (parityCount x-14)]
lemma highLimit (g : Good x) (e : D x i j=20) (h : 40 ≤ H x i+H x j) (v : I) (vi : v≠i) (vj : v≠j) :
    H x v ≤ 40 := by
  have y (a : J) : 12*(X x v a*s x a)-24*(X x v a*X x i a)-24*(X x v a*X x j a) ≤
      4*s x a^2+16*U x i j a^2-16*(X x i a*s x a)-16*(X x j a*s x a)+9 := by
    unfold U; nlinarith only [sq_nonneg (2*s x a-4*(X x i a+X x j a)-3*X x v a),Xsq x v a]
  have t := sum_le_sum (s:=univ) (fun a _ => y a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_ofNat,U2,e] at t
  have l := (noNegativeTotal g).2.2.1;have u := dotMax g vi;have z := dotMax g vj
  unfold H A dot at *; omega
lemma fourAt20 (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4) :
    deg x 16 i + deg x 16 j ≤ 8 := by
  by_contra! bad
  obtain ⟨T,s,u⟩ := pickBoth e.ge 16 (by decide) 9 (by omega)
  have y := jointSOS g e.ge (Subset.refl (both x i j 18)) s 7 (by decide)
  rw [e,cardBoth x i j e.ge 18 (by decide),d,u] at y;norm_num at y
noncomputable def posScore (x : Code 54) (v : I) := max 0 (score x v+score x (mate x v))
lemma posMate (g : Good x) (v : I) : posScore x (mate x v)=posScore x v := by
  unfold posScore;rw [invM g,add_comm]
lemma posTotal (g : Good x) : (∑ v, posScore x v) ≤ 2*S x+2 := by
  let f (v : I) := if v ∈ debt x then 0 else score x v
  have y (v : I) : posScore x v=f v+f (mate x v) := by
    unfold f posScore; simp only [debtMate g]; split
    · rename_i h; have := (mem_filter.mp h).2.2;omega
    rename_i h; have l : 0 ≤ score x v+score x (mate x v) := by
      by_contra! bad; exact h (mem_filter.mpr ⟨mem_univ _,(sharpPay g v bad).1,bad⟩)
    omega
  have h (v : I) : posScore x v ≤ score x v+score x (mate x v)+(if v ∈ debt x then 1 else 0) := by
    rw [y]; unfold f; simp only [debtMate g];have := pairFloor g v;split <;> omega
  have z := sum_le_sum (s:=univ) (fun v _ => h v)
  simp only [sum_add_distrib,pairSum g,← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter] at z
  have t : (∑ v, posScore x v) = 2*∑ v, f v := by simp only [y,pairSum g,two_mul]
  have := (debtLower g).2.2; unfold S;omega
lemma posOne (g : Good x) (u : S x ≤ 2) (v : I) (e : 20 ≤ D x v (mate x v)) : posScore x v ≤ 3 := by
  have n : v ≠ mate x v := by intro h; rw [← h,Dself] at e;omega
  have t := sum_le_sum_of_subset_of_nonneg (f:=posScore x) (subset_univ ({v,mate x v} : Finset I))
    (fun i _ _ => le_max_left _ _)
  rw [sum_pair n,posMate g] at t; have := posTotal g;omega

end A25.EvenCase