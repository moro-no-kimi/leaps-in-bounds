import LeapsInBounds.Proofs.A25.Slice22Four4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma sixDemand (g : Good x) (T : Finset I) (sz : (T.card:ℤ)=6) (s0 : ∀ a, vec x T a=s x a)
    (z : leanRoot x i) : 1 ≤ ∑ v ∈ T, E x 18 i v := by
  by_contra! low
  have ds (v : I) (hv : v ∈ T) : 8 ∣ dot x i v-1 := by
    have t := single_le_sum (f:=E x 18 i) (fun w _ => eNonneg x 18 i w) hv
    have r : D x i v≠18 := by intro h;rw [show E x 18 i v=1 by simp [E,h]] at t;exact (not_le.mpr low) t
    have b : D x i v≠14 := by intro h;have u := degHere x i v;rw [h,z.2.1] at u;omega
    rw [dot_dist];by_cases n : i=v
    · subst v;rw [Dself];decide
    have := z.2.2 v;have := lengths g i v n;omega
  have d := dvd_sum ds;rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sz,← rowVec] at d
  simp only [s0] at d
  change 8 ∣ H x i-6*1 at d;have := (leanRootFacts g z).2.2.1;omega
lemma sixIncidence (g : Good x) (T : Finset I) (sz : (T.card:ℤ)=6) (s0 : ∀ a, vec x T a=s x a) :
    22 ≤ ∑ v ∈ T, deg x 18 v := by
  classical
  have q (w : I) : (if w ∈ cleanRows x then (1:ℤ) else 0) ≤ ∑ v ∈ T, E x 18 w v := by
    split
    · rename_i y;exact sixDemand g T sz s0 (mem_filter.mp y).2
    exact sum_nonneg fun v _ => eNonneg _ _ _ _
  have y := sum_le_sum (s:=univ) fun w _ => q w
  rw [sum_boole,filter_mem_eq_inter,univ_inter,sum_comm] at y
  have e (v : I) : (∑ w, E x 18 w v)=deg x 18 v := sum_congr rfl fun w _ => Esymm x 18 w v
  simp only [e] at y;have := rootCount g;omega

theorem fiveMarks (g : Good x) (e : D x i j=22) : 5 ≤ deg x 14 i+deg x 14 j := by
  by_contra! low
  obtain ⟨a,u⟩ := openFull g e (by omega)
  let T := (open22 x i j)ᶜ
  have sz : (T.card:ℤ)=6 := by unfold T;rw [card_compl,Fintype.card_fin];omega
  have y (b : J) : vec x T b=s x b := by
    have v : vec x (open22 x i j) b+vec x T b=s x b := sum_add_sum_compl _ _
    rw [u] at v;omega
  have hi : i ∈ T := by simp [T,open22]
  have hj : j ∈ T := by simp [T,open22]
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have vi := ((isoInfo g (show 20 ≤ D x i j by omega)).2.1 e).2
  have vj := ((isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e];decide)).2.1 (by rw [Dsymm,e])).2
  have h (v : I) : deg x 18 v ≤ 5-(if v=i then 5 else 0)-(if v=j then 5 else 0) := by
    have := cap18 g v;split_ifs <;> subst_vars <;> first | contradiction | omega
  have l := sum_le_sum (s:=T) fun v _ => h v
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sz,sum_ite_eq',sum_ite_eq',ite_eq_left hi,ite_eq_left hj] at l
  have := sixIncidence g T sz y;omega

end A25.EvenCase