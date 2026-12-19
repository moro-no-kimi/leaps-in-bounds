import LeapsInBounds.Proofs.A25.EdgeResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {y : I}

lemma spareTips (_g : Good x) (di : deg x 18 i=5) (e : D x i j=18) (t : D x i y=18) (ne : j≠y) (a : J) :
    -3 ≤ Y x i a-X x j a-X x y a ∧ Y x i a-X x j a-X x y a ≤ 3 := by
  have m : y ∈ arms x i j := memArms.mpr ⟨ne.symm,t⟩
  have s : j ∈ shell x i 18 := mem_filter.mpr ⟨mem_univ _,e⟩
  let T := (arms x i j).erase y
  have h : (T.card:ℤ)=3 := by unfold T; rw [card_erase_of_mem m]; have := armSize e di; omega
  have f : Y x i a-X x j a-X x y a=∑ v ∈ T, X x v a := by
    unfold T;rw [sum_erase_eq_sub m];unfold Y vec arms;rw [sum_erase_eq_sub s]
  have r := sum_le_sum (s:=T) (fun v _ => show (-1:ℤ) ≤ X x v a by have := Xpm x v a;omega)
  have b := sum_le_sum (s:=T) (fun v _ => show X x v a ≤ 1 by have := Xpm x v a;omega)
  rw [sum_const,nsmul_eq_mul,h] at r b;omega

lemma loneCell (g : Good x) (di : deg x 18 i=5) (e : D x i j=18) (t : D x i y=18) (ne : j≠y) (k : I) (a : J) :
    0 ≤ (X x i a+X x j a+X x y a+X x k a)*(signStar x i a + X x k a) := by
  have r := spareTips g di e t ne a
  have b := Xpm x i a;have c := Xpm x j a; have d := Xpm x y a; have l := Xpm x k a
  have f := starPM g di a
  unfold signStar at f ⊢
  rcases lt_trichotomy (2*X x i a + Y x i a + X x k a) 0 with u|u|u
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) u.le
  · rw [u,mul_zero]
  · exact mul_nonneg (by omega) u.le

lemma loneBack (g : Good x) (di : deg x 18 i=5) (e : D x i j=18) (t : D x i y=18) (ne : j≠y) (n : k≠i)
    (v : D x j k=18) (r : D x y k=18) : ip (X x k) (signStar x i) ≤ -17 := by
  have l : k≠j := by rintro rfl; rw [Dself] at v;omega
  have d : D x i k ≠ 18 := by intro a;have := starClean g i di j k e a l.symm;omega
  have h (z : I) (hz : z ∈ shell x i 18) : dot x k z ≤ 1-(if z=j then 12 else 0)-(if z=y then 12 else 0) := by
    by_cases b : z=j
    · subst z;rw [dot_dist,Dsymm,v,ite_eq_left rfl,ite_eq_right ne];decide
    rw [ite_eq_right b];by_cases c : z=y
    · subst z;rw [dot_dist,Dsymm,r,ite_eq_left rfl];decide
    rw [ite_eq_right c,sub_zero,sub_zero];exact dotMax g (by rintro rfl;exact d (mem_filter.mp hz).2)
  have q := sum_le_sum h
  have s : j ∈ shell x i 18 := mem_filter.mpr ⟨mem_univ _,e⟩
  have z : y ∈ shell x i 18 := mem_filter.mpr ⟨mem_univ _,t⟩
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,shell_card,di,sum_ite_eq',ite_eq_left s,ite_eq_left z,← ipShell] at q
  have w : ip (X x k) (signStar x i) = 2*ip (X x k) (X x i)+ip (X x k) (Y x i) := by
    simp only [ip,signStar,mul_add,mul_left_comm (X x k _) (2:ℤ),sum_add_distrib,← mul_sum]
  have b : ip (X x k) (X x i) ≤ 1 := dotMax g n
  omega

theorem noLoneSquare (g : Good x) (di : deg x 18 i=5) (e : D x i j=18) (t : D x i y=18) (ne : j≠y) (n : k≠i)
    (v : D x j k=18) (r : D x y k=18) : False := by
  have z := sum_nonneg (s:=univ) (fun a _ => loneCell g di e t ne k a)
  simp only [add_mul] at z
  simp only [mul_add,sum_add_distrib] at z
  change 0 ≤ ip (X x i) (signStar x i)+ip (X x i) (X x k)+(ip (X x j) (signStar x i)+ip (X x j) (X x k))+
    (ip (X x y) (signStar x i)+ip (X x y) (X x k))+(ip (X x k) (signStar x i)+ip (X x k) (X x k)) at z
  have b : ip (X x i) (X x k) ≤ 1 := dotMax g n.symm
  rw [sideRoot x di,sideHit g di (show D x j i=18 by rw [Dsymm,e]),sideHit g di (show D x y i=18 by rw [Dsymm,t]),
    ipLine x j k,ipLine x y k,ipLine x k k,v,r,Dself] at z
  have := loneBack g di e t ne n v r; omega

end A25.EvenCase