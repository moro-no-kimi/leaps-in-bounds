import LeapsInBounds.Proofs.A25.Shadow4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma shadowCore (g : Good x) (e : D x i j=18) (d : deg x 18 i=5) (c : deg x 16 i=3)
    (q : deg x 18 j=5) (v : I) (z : v=i ∨ v=j ∨ D x i v=18 ∨ D x i v=16 ∨ D x j v=18) :
    ip (shadow x i j) (X x v) ≤ 1 := by
  rw [shadowValue g e d c q]
  have h : coefS x i j v≠0 := by
    simp only [coefS,memArms,shell,mem_filter,mem_univ,true_and];split_ifs <;> first | decide | tauto
  have := (shadowToll g e d c q v).resolve_left h;omega

theorem shadowSign (g : Good x) (e : D x i j=18) (d : deg x 18 i=5) (c : deg x 16 i=3)
    (q : deg x 18 j=5) (a : J) : shadow x i j a=1 ∨ shadow x i j a= -1 := by
  have r := shadowCore g e d c q
  have t := armSize (show D x j i=18 by rw [Dsymm,e]) q
  have u := (shell_card x i 18).trans d;have w := (shell_card x i 16).trans c
  have b : ip (shadow x i j) (shadow x i j) ≤ 25 := by
    have p := sum_le_sum (s:=shell x i 18) fun v hv => r v (.inr (.inr (.inl (mem_filter.mp hv).2)))
    have s := sum_le_sum (s:=shell x i 16) fun v hv => r v (.inr (.inr (.inr (.inl (mem_filter.mp hv).2))))
    have l := sum_le_sum (s:=arms x j i) fun v hv => r v (.inr (.inr (.inr (.inr (memArms.mp hv).2))))
    rw [sum_const,nsmul_eq_mul,u] at p;rw [sum_const,nsmul_eq_mul,w] at s;rw [sum_const,nsmul_eq_mul,t] at l
    rw [shadowLine];have := r i (.inl rfl);have := r j (.inr (.inl rfl));unfold I at *;omega
  have nn (v : J) (_ : v ∈ univ) : 0 ≤ shadow x i j v*shadow x i j v-1 := by
    have h := vecParity x (shell x i 16) v;have m := vecParity x (arms x j i) v;rw [w] at h;rw [t] at m
    have z : shadow x i j v%2=1 := by unfold shadow;omega
    have y := sq_ge_one_of_odd z;rw [sq] at y;omega
  have z := single_le_sum nn (mem_univ a)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  unfold ip at b
  have h : shadow x i j a*shadow x i j a ≤ 1 := by omega
  have y := nn a (mem_univ a)
  rcases le_or_gt (shadow x i j a) 0 with v|v
  · right;nlinarith only [h,y,v]
  left;nlinarith only [h,v]

end A25.EvenCase
