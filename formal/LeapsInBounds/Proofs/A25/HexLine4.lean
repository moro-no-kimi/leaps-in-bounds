import LeapsInBounds.Proofs.A25.ShardResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma hexRelation (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=6) (v : I) :
    (∑ z ∈ both x i j 18, gap x v z)+3*(gap x v i+gap x v j) =
     3+(if v ∈ both x i j 18 then 6 else 0)+(if v=i then 18 else 0)+(if v=j then 18 else 0) := by
  have c := (cardBoth x i j e.ge 18 (by decide)).trans d
  have t := pairedStarNorm g e;rw [c] at t;norm_num at t
  have h (a : J) : vec x (both x i j 18) a= -3*U x i j a := by
    have r := single_le_sum (s:=univ) (f:=fun b => (3*U x i j b+vec x (both x i j 18) b)^2)
      (fun b _ => sq_nonneg _) (mem_univ a)
    nlinarith only [r,t]
  have b := rowVec x v (both x i j 18)
  simp only [h,U,mul_add,mul_left_comm (X x v _) (-3:ℤ),sum_add_distrib,← mul_sum] at b
  change -3*dot x v i + -3*dot x v j = _ at b
  simp only [gapLine g,diagU,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_ite_eq,c] at b
  split_ifs at * <;> omega

lemma hexShort (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=6)
    (u : I) (hu : u ∈ both x i j 18) (v : I) : D x u v < 20 := by
  by_cases n : v=i
  · subst v;rw [Dsymm];have := inBoth.mp hu;have := perimeter x i j u;omega
  by_cases m : v=j
  · subst v;rw [Dsymm];have := inBoth.mp hu;have := perimeter x i j u;omega
  have r := hexRelation g e d v
  have t := single_le_sum (f:=gap x v) (fun k _ => gapNN g v k) hu
  have l : gap x v u ≤ 3 := by
    split at r
    · rename_i a;have h := inBoth.mp a;rw [Dsymm x i v,Dsymm x j v] at h
      rcases h with h|h
      · have p : gap x v i=3 := by simp [gap,n,h]
        linarith only [r,p,t,gapNN g v j]
      have p : gap x v j=3 := by simp [gap,m,h]
      linarith only [r,p,t,gapNN g v i]
    linarith only [r,t,gapNN g v i,gapNN g v j]
  rw [Dsymm];by_cases p : v=u
  · subst v;rw [Dself];decide
  unfold gap at l;rw [ite_eq_right p] at l;omega

end A25.EvenCase