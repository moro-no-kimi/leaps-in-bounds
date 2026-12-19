import LeapsInBounds.Proofs.A25.ClosedCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def hex (x : Code 54) (i j : I) := insert i (insert j (both x i j 18))
lemma hexEnds (e : D x i j=20) : i≠j ∧ i ∉ both x i j 18 ∧ j ∉ both x i j 18 := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  simp [n,inBoth,Dself,e,Dsymm x j i]
lemma hexToken (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=6) (v : I)
    (hv : v ∉ hex x i j) : 1 ≤ ∑ k ∈ hex x i j, (E x 18 v k+E x 14 v k) := by
  obtain ⟨n,a,b⟩ := hexEnds e
  simp only [hex,mem_insert,not_or] at hv
  have h := hexRelation g e d v
  rw [ite_eq_right hv.2.2,ite_eq_right hv.1,ite_eq_right hv.2.1] at h
  have p : (∑ z ∈ both x i j 18, gap x v z)+3*(gap x v i+gap x v j)=3 := by simpa using h
  have nn := sum_nonneg (s:=both x i j 18) fun z _ => gapNN g v z
  have r := sum_nonneg (s:=both x i j 18) fun z _ => add_nonneg (eNonneg x 18 v z) (eNonneg x 14 v z)
  have ni : i ∉ insert j (both x i j 18) := by simp [a,n]
  rw [hex,sum_insert ni,sum_insert b]
  have := gapNN g v i;have := gapNN g v j
  by_cases z : gap x v i+gap x v j=0
  · have t := tokenSum g (both x i j 18) v (by linarith only [p,z])
    exact t.trans (le_add_of_nonneg_of_le (add_nonneg (eNonneg _ _ _ _) (eNonneg _ _ _ _))
      (le_add_of_nonneg_left (add_nonneg (eNonneg _ _ _ _) (eNonneg _ _ _ _))))
  have y : gap x v i+gap x v j=1 := by omega
  have l : 1 ≤ (E x 18 v i+E x 14 v i)+(E x 18 v j+E x 14 v j) := by
    have := g v i hv.1;have := g v j hv.2.1
    unfold gap at y;rw [ite_eq_right hv.1,ite_eq_right hv.2.1] at y;unfold E;split_ifs <;> omega
  linarith only [l,r]

lemma hexExits (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=6) :
    (∑ v ∈ (hex x i j)ᶜ, ∑ k ∈ hex x i j, E x 18 v k) ≤ 24 := by
  obtain ⟨n,a,b⟩ := hexEnds e
  have ni : i ∉ insert j (both x i j 18) := by simp [a,n]
  have y (v : I) (hv : v ∈ (hex x i j)ᶜ) : (∑ k ∈ hex x i j, E x 18 v k) = ∑ k ∈ both x i j 18, E x 18 k v := by
    have t := mem_compl.mp hv;simp only [hex,mem_insert,inBoth,not_or] at t
    rw [hex,sum_insert ni,sum_insert b,Esymm x 18 v i,Esymm x 18 v j]
    rw [show E x 18 i v=0 from ite_eq_right t.2.2.1,show E x 18 j v=0 from ite_eq_right t.2.2.2,zero_add,zero_add]
    exact sum_congr rfl fun k _ => Esymm x 18 v k
  rw [sum_congr rfl y,sum_comm]
  have t (k : I) (hk : k ∈ both x i j 18) : ∑ v ∈ (hex x i j)ᶜ, E x 18 k v ≤ 4 := by
    have q : 1 ≤ ∑ v ∈ hex x i j, E x 18 k v := by
      rcases inBoth.mp hk with p|p
      · have r := single_le_sum (f:=E x 18 k) (fun v _ => eNonneg x 18 k v) (show i ∈ hex x i j by simp [hex])
        simpa [E,Dsymm x k i,p] using r
      have r := single_le_sum (f:=E x 18 k) (fun v _ => eNonneg x 18 k v) (show j ∈ hex x i j by simp [hex])
      simpa [E,Dsymm x k j,p] using r
    have w : (∑ v ∈ hex x i j, E x 18 k v)+(∑ v ∈ (hex x i j)ᶜ, E x 18 k v) = deg x 18 k := sum_add_sum_compl _ _
    have := cap18 g k;omega
  have u := sum_le_sum t;rw [sum_const,nsmul_eq_mul,cardBoth x i j e.ge 18 (by decide),d] at u;exact u

end A25.EvenCase
