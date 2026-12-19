import LeapsInBounds.Proofs.A25.CrossChoice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma scoreNoLast (g : Good x) : S x=3*(270-N x 18)+N x 14-8*N x 20-15*N x 22 := by
  have h := (middleTotals g).1
  unfold S score; simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold N at *;norm_num;linarith only [h]

lemma pairDef (_g : Good x) (ne : i≠j) :
    (∑ v ∈ ({i,j} : Finset I)ᶜ, deficit x v)=260-N x 18+deg x 18 i+deg x 18 j := by
  have h := sum_add_sum_compl ({i,j} : Finset I) (deficit x)
  rw [sum_pair ne,deficitSum4] at h
  have d : deficit x i=5-deg x 18 i := rfl; have c : deficit x j=5-deg x 18 j := rfl
  omega

theorem noLong260 (g : Good x) (n : N x 18=260) (e : D x i j=22) : False := by
  have h : 20 ≤ D x i j := by omega
  have f : D x j i=22 := by rw [Dsymm,e]
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have d := ((isoInfo g h).2.1 e).2;have c := ((isoInfo g (i:=j) (j:=i) (by omega)).2.1 f).2
  have p := pairDef g ne
  have sat (v : I) (vi : v≠i) (vj : v≠j) : deg x 18 v=5 := by
    have y := single_le_sum (f:=deficit x) (fun r _ => defPos4 g r) (show v ∈ ({i,j} : Finset I)ᶜ by simp [vi,vj])
    rw [p] at y;have := cap18 g v;unfold deficit at y;omega
  have b : N x 14 ≤ 32 := by
    have s : 1 ≤ N x 22 := by
      have y := degHere x i j;rw [e] at y;exact y.trans (single_le_sum (fun v _ => deg_nn x 22 v) (mem_univ i))
    have := countEven x 22 (by decide)
    have := (flatTotals g).1;have := scoreNoLast g;have := budget32 g;have := sq_nonneg (parityCount x-11)
    have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i);omega
  obtain ⟨a,u,hu,m,r,z⟩ := crossSite g e.ge
  have l : lightBank x a u := by
    by_contra bad;unfold lightBank at bad;push Not at bad
    obtain ⟨v,hv,t⟩ := bad;have s := blindCap g (blindTip hv t)
    have vi : v≠i := by rintro rfl;have := t j (fun p => r ⟨hv,p⟩);omega
    have vj : v≠j := by rintro rfl;have := t i (fun p => r ⟨p,hv⟩);omega
    have := sat v vi vj;omega
  have zero : (∑ v, residualD x v)=0 := by
    apply sum_eq_zero;intro v _;have := fun vi vj => sat v vi vj
    unfold residualD;by_cases vi : v=i
    · subst v;rw [d];decide
    by_cases vj : v=j
    · subst v;rw [c];decide
    rw [sat v vi vj];decide
  have y (v : I) (_ : v ∈ bank x a u) : tired x v ≤ (if v=i then 1 else 0)+(if v=j then 1 else 0) := by
    by_cases vi : v=i
    · unfold tired;split_ifs <;> omega
    by_cases vj : v=j
    · unfold tired;split_ifs <;> omega
    rw [tired,sat v vi vj];split_ifs <;> omega
  have q := sum_le_sum y;rw [sum_add_distrib,sum_ite_eq',sum_ite_eq'] at q
  have := crossChoice g h hu m l r z;have := fiveMarks g e
  have y0 : (∑ v ∈ bank x a u, tired x v) ≤ 1 := by split_ifs at q <;> first | omega | exact (r ⟨by assumption,by assumption⟩).elim
  omega

end A25.EvenCase