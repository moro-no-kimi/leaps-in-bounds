import LeapsInBounds.Proofs.A25.ExactCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma exactSites (g : Good x) (n : N x 18=260) (e : D x i j=20) (b : x i a=x j a) :
    ev x a=1 ∧ pref x i a=1 := by
  have h : ∃ c, ev x c=1 ∧ x i c≠x j c := by
    by_contra! bad
    have w : parityCount x=activeSame x i j := by
      unfold activeSame same;rw [sum_filter];apply sum_congr rfl;intro c _
      rcases classVal x c with r|r
      · rw [r];split <;> rfl
      rw [ite_eq_left (bad c r)]
    have := activeSameBound x i j;have := (exactBudget g n).2.2.1;omega
  obtain ⟨c,q,z⟩ := h
  have t := (exactCross g n e q z).1
  let f (v : J) := 4*Z x i j v-(X x i v*s x v+X x j v*s x v)
  have u (v : J) (_ : v ∈ univ) : 0 ≤ f v := by
    unfold f;rw [sameBit];have := flatCol g v
    rcases Xpm x i v with hi|hi <;> rcases Xpm x j v with hj|hj <;> rw [hi,hj] <;> norm_num <;> omega
  have y := single_le_sum u (mem_univ a)
  unfold f at y;rw [sum_sub_distrib,← mul_sum,sum_add_distrib,sizeZ,Z,ite_eq_left b] at y
  have r : X x i a=X x j a := by simp [X,b]
  unfold H at t;rw [← r] at y
  have := (prefEq g i a);have := classVal x a;unfold pref at *;split <;> omega

lemma marked20 (g : Good x) (n : N x 18=260) : ∃ i j, D x i j=20 ∧ 3 ≤ deg x 14 i := by
  obtain ⟨i,j,e|e⟩ := middleEdge g
  · have := exactPair g n e
    by_cases h : 3 ≤ deg x 14 i
    · exact ⟨i,j,e,h⟩
    exact ⟨j,i,by rw [Dsymm,e],by omega⟩
  have := farCount x i j (by omega);rw [e] at this;have := at260 g n;omega
lemma other20 (g : Good x) (n : N x 18=260) (e : D x i j=20) : ∃ k l, k≠i ∧ k≠j ∧ D x k l=20 := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  by_contra! bad
  have h := sum_add_sum_compl ({i,j} : Finset I) (deg x 20)
  have p (v : I) (hv : v ∈ ({i,j} : Finset I)ᶜ) : deg x 20 v=0 := by
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hv
    exact sum_eq_zero fun w _ => ite_eq_right (bad v w hv.1 hv.2)
  rw [sum_eq_zero p,sum_pair ne] at h
  have t := (at260 g n).1;unfold N at t
  have ai := (farIso g e.ge).1;have aj := (farIso g f.ge).1
  have st := h.trans t
  have := deg_nn x 22 i;have := deg_nn x 24 i;have := deg_nn x 22 j;have := deg_nn x 24 j;omega

end A25.EvenCase