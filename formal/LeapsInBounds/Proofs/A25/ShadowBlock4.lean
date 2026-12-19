import LeapsInBounds.Proofs.A25.ShadowSign4
import LeapsInBounds.Proofs.A25.Upper54
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

/-- Exclusion at 55 forces a blocker for each putative 55th sign row. -/
lemma meets54 (g : Good x) (Z : J → ℤ) (sgn : ∀ a, Z a=1 ∨ Z a= -1)
    (par : ∀ v, ip Z (X x v)%4=1) : ∃ v, 5 ≤ ip Z (X x v) := by
  by_contra! h
  let w : Word := fun a => decide (Z a= -1)
  have y (a : J) : sg (w a)=Z a := by rcases sgn a with q|q <;> simp [w,q,sg,bit]
  let z : Code 55 := Fin.cons w x
  have r (v : I) : 12 ≤ D z 0 v.succ ∧ D z 0 v.succ%2=0 := by
    have n : ip Z (X x v)=25-2*D z 0 v.succ := by
      rw [← dot_dist];simp only [dot,ip,X,z,Fin.cons_zero,Fin.cons_succ,y]
    have := par v;have := h v;omega
  apply exclude55;refine ⟨z,?_⟩
  intro u v;induction u using Fin.cases <;> induction v using Fin.cases
  · intro n;contradiction
  · rename_i v;intro _;exact r v
  · rename_i u;intro _;rw [Dsymm];exact r u
  rename_i u v;intro n
  have t := g u v (fun eq => n (congrArg Fin.succ eq))
  simpa only [D,z,Fin.cons_succ] using t

theorem shadowBlock (g : Good x) (e : D x i j=18) (d : deg x 18 i=5) (c : deg x 16 i=3)
    (q : deg x 18 j=5) : ∃ v, D x i v=12 ∧ D x j v ≤ 14 ∧
      (∀ k, D x i k=18 → D x k v ≤ 16) ∧ tollS x i j v ≤ 5 := by
  have h (v : I) : ip (shadow x i j) (X x v)%4=1 := by rw [shadowValue g e d c q];omega
  obtain ⟨v,a⟩ := meets54 g _ (shadowSign g e d c q) h
  have out : ¬(v=i ∨ v=j ∨ D x i v=18 ∨ D x i v=16 ∨ D x j v=18) := by
    intro z;have := shadowCore g e d c q v z;omega
  have ce : coefS x i j v=0 := by
    push Not at out
    simp [coefS,memArms,shell,Ne.symm out.1,Ne.symm out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2]
  rw [shadowValue g e d c q,ce] at a
  have toll : tollS x i j v ≤ 5 := by omega
  have lo (T : Finset I) : 0 ≤ ∑ u ∈ T, gap x u v := sum_nonneg fun u _ => gapNN g u v
  have le1 := lo (shell x i 18);have le2 := lo (shell x i 16);have le3 := lo (arms x j i)
  have u := gapNN g i v;have b := gapNN g j v
  have sub (k : I) (l : D x i k=18) := single_le_sum (s:=shell x i 18) (f:=fun r => gap x r v)
    (fun r _ => gapNN g r v) (show k ∈ shell x i 18 by simp [shell,l])
  have jj := sub j e
  have ni : i≠v := by tauto
  have nj : j≠v := by tauto
  have y : gap x i v=(D x i v-12)/2 := by rw [gap,ite_eq_right ni]
  have z : gap x j v=(D x j v-12)/2 := by rw [gap,ite_eq_right nj]
  have := g i v ni;have := g j v nj
  refine ⟨v,?_,?_,?_,toll⟩ <;> unfold tollS at toll <;> unfold I at *
  · omega
  · omega
  intro k w;have t := sub k w;have r : k≠v := by rintro rfl;tauto
  have := g k v r
  have l : gap x k v=(D x k v-12)/2 := by rw [gap,ite_eq_right r]
  omega

end A25.EvenCase