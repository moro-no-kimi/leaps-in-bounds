import LeapsInBounds.Proofs.A25.PulseResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

/-- Positive integral shadow of the 13 rows around a mixed saturated edge. -/
def shadow (x : Code 54) (i j : I) (a : J) :=
  6*X x i a+2*X x j a+2*Y x i a+vec x (shell x i 16) a+vec x (arms x j i) a

def tollS (x : Code 54) (i j v : I) :=
  6*gap x i v + 2*gap x j v + 2*(∑ u ∈ shell x i 18, gap x u v)+
    (∑ u ∈ shell x i 16, gap x u v)+(∑ u ∈ arms x j i, gap x u v)
def coefS (x : Code 54) (i j v : I) : ℤ :=
  (if i=v then 6 else 0)+(if j=v then 2 else 0)+(if v ∈ shell x i 18 then 2 else 0)+
    (if v ∈ shell x i 16 then 1 else 0)+(if v ∈ arms x j i then 1 else 0)

lemma shadowLine (x : Code 54) (i j : I) (f : J → ℤ) : ip f (shadow x i j) =
    6*ip f (X x i)+2*ip f (X x j)+2*(∑ u ∈ shell x i 18, ip f (X x u))+
      (∑ u ∈ shell x i 16, ip f (X x u))+(∑ u ∈ arms x j i, ip f (X x u)) := by
  rw [← vein,← vein,← vein]
  simp only [ip,shadow,Y,mul_add,mul_left_comm (f _) (2:ℤ),mul_left_comm (f _) (6:ℤ),sum_add_distrib,← mul_sum]
lemma shadowValue (g : Good x) (e : D x i j=18) (d : deg x 18 i=5) (c : deg x 16 i=3)
    (q : deg x 18 j=5) (v : I) : ip (shadow x i j) (X x v)=25+24*coefS x i j v-4*tollS x i j v := by
  have y (u : I) : ip (X x v) (X x u)=1+24*diagU u v-4*gap x u v := by rw [ipComm];exact gapLine g u v
  rw [ipComm,shadowLine]
  simp only [y,diagU,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,shell_card,d,c,
    armSize (show D x j i=18 by rw [Dsymm,e]) q,sum_ite_eq',coefS,tollS]
  split_ifs <;> ring

lemma shadowToll (g : Good x) (e : D x i j=18) (d : deg x 18 i=5) (c : deg x 16 i=3)
    (q : deg x 18 j=5) (v : I) : coefS x i j v=0 ∨ 6+6*coefS x i j v ≤ tollS x i j v := by
  have f : D x j i=18 := by rw [Dsymm,e]
  have lo (T : Finset I) : 0 ≤ ∑ u ∈ T, gap x u v := sum_nonneg fun u _ => gapNN g u v
  have le1 := lo (shell x i 18);have le2 := lo (shell x i 16);have le3 := lo (arms x j i)
  have a := gapNN g i v;have b := gapNN g j v
  by_cases h : v=i
  · subst v
    have row (r : ℤ) (nr : r≠0) : (∑ u ∈ shell x i r, gap x u i)=deg x r i*((r-12)/2) := by
      have t (u : I) (hu : u ∈ shell x i r) : gap x u i=(r-12)/2 := by
        have k := (mem_filter.mp hu).2
        by_cases ne : u=i
        · subst u;rw [Dself] at k;omega
        rw [gapRev,gap,ite_eq_right (Ne.symm ne),k]
      rw [sum_congr rfl t,sum_const,nsmul_eq_mul,shell_card]
    right;unfold tollS;rw [row 18 (by decide),row 16 (by decide),c,d]
    have k : j≠i := by rintro rfl;rw [Dself] at e;omega
    have z : gap x j i=3 := by rw [gap,ite_eq_right k,f];decide
    have ce : coefS x i j i=6 := by simp [coefS,shell,arms,Dself,k]
    rw [ce]
    unfold I at *;omega
  by_cases h1 : v=j
  · subst v
    have t (u : I) (hu : u ∈ arms x j i) : gap x u j=3 := by
      have k := (memArms.mp hu).2
      have n : j≠u := by rintro rfl;rw [Dself] at k;omega
      rw [gapRev,gap,ite_eq_right n,k];decide
    right;unfold tollS;rw [sum_congr rfl t,sum_const,nsmul_eq_mul,armSize f q]
    have r : gap x i j=3 := by rw [gap,ite_eq_right (Ne.symm h),e];decide
    have ce : coefS x i j j=4 := by simp [coefS,Ne.symm h,memArms,shell,e,Dself]
    rw [ce];unfold I at *;omega
  have t : D x j v=18 → D x i v=12 := fun z => armDist g f q (memArms.mpr ⟨h,z⟩)
  have y : gap x i v=(D x i v-12)/2 := by rw [gap,ite_eq_right (Ne.symm h)]
  have z : gap x j v=(D x j v-12)/2 := by rw [gap,ite_eq_right (Ne.symm h1)]
  have ce : coefS x i j v=(if D x i v=18 then 2 else 0)+(if D x i v=16 then 1 else 0)+(if D x j v=18 then 1 else 0) := by
    simp [coefS,Ne.symm h,Ne.symm h1,memArms,shell,h]
  have jj := single_le_sum (s:=shell x i 18) (f:=fun u => gap x u v) (fun u _ => gapNN g u v) (show j ∈ shell x i 18 by simp [shell,e])
  rw [ce];unfold tollS;unfold I at *
  split_ifs <;> first | (left;norm_num;done) | (right;omega)

end A25.EvenCase