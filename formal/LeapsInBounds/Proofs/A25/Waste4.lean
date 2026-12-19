import LeapsInBounds.Proofs.A25.Distinct4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma jointNN (g : Good x) (s : 28 ≤ S x) (v : I) : 0 ≤ jointWaste x v ∧
    (1 ≤ deg x 14 v → 2 ≤ jointWaste x v) := by
  have := wasteCases g s v;have := deg_nn x 14 v;have := deg_nn x 14 (mate x v);omega
lemma waste22 (g : Good x) (s : 28 ≤ S x) (e : D x i j=22) :
    270-N x 18+6 ≤ 3*S x := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have p : 2 ≤ jointWaste x i := by
    have t := cost22 g e;have z := wasteCases g s i
    rw [matchEq g (show 20 ≤ D x i j by omega)] at z;omega
  have q : 2 ≤ jointWaste x j := by
    unfold jointWaste at p ⊢; rw [matchEq g (show 20 ≤ D x i j by omega)] at p
    rw [matchEq g (show 20 ≤ D x j i by rw [Dsymm,e];decide)];omega
  have r (v : I) : (if v=i then (2:ℤ) else 0)+(if v=j then 2 else 0)+2*mark14 x i j v ≤ jointWaste x v := by
    by_cases a : v=i
    · subst v;simpa [mark14,Dself,Dsymm x j i,e,n] using p
    by_cases b : v=j
    · subst v;simpa [mark14,Dself,e,Ne.symm n] using q
    rw [ite_eq_right a,ite_eq_right b];unfold mark14;split
    · rename_i y
      apply (jointNN g s v).2
      rcases y with z|z
      · have t := degHere x v i;rw [Dsymm,z] at t;exact t
      have t := degHere x v j;rw [Dsymm,z] at t;exact t
    simpa using (jointNN g s v).1
  have r1 := sum_le_sum (s:=univ) (fun v _ => r v)
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,wasteSum g] at r1
  have := distinct22 g e;omega
lemma wasteCap (g : Good x) (s : 28 ≤ S x) (i : I) : jointWaste x i ≤ 3*S x-(270-N x 18) ∨ mate x i=i := by
  by_cases n : mate x i=i
  · exact .inr n
  have t := sum_le_sum_of_subset_of_nonneg (f:=jointWaste x) (subset_univ {mate x i,i})
    (fun v _ _ => (jointNN g s v).1)
  rw [sum_pair n,wasteSum g] at t;unfold jointWaste at t ⊢;rw [invM g] at t;omega

theorem wasteSix (g : Good x) (s : 28 ≤ S x) : 270-N x 18=3*S x ∨ 270-N x 18+6 ≤ 3*S x := by
  by_cases low : 270-N x 18+6 ≤ 3*S x
  · exact .inr low
  have w (i : I) : jointWaste x i=3*(deg x 14 i+deg x 14 (mate x i)) := by
    rcases wasteCases g s i with z|⟨e,_⟩|z
    · have m := (wasteCap g s i).resolve_left (by omega)
      have t := single_le_sum (s:=univ) (f:=jointWaste x) (fun v _ => (jointNN g s v).1) (mem_univ i)
      rw [wasteSum g] at t
      rcases matchCases x i with ⟨_,p⟩|e
      · unfold jointWaste waste at z t ⊢;rw [m,solo x p] at z t ⊢;have := cap18 g i;have := deg_nn x 14 i;unfold deficit at *;omega
      rw [m,Dself] at e;omega
    · exact (low (waste22 g s e)).elim
    exact z
  have t := sum_congr (s₁:=univ) rfl (fun i _ => w i)
  rw [wasteSum g,← mul_sum,pairSum g] at t;have := countEven x 14 (by decide);have := straightRate g;unfold N at *;unfold I at *;omega

theorem rate180 (g : Good x) : 180 ≤ N x 18 := by
  have := rate176 g;have := wasteSix g;have := straightRate g;omega

end A25.EvenCase
