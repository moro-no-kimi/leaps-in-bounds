import LeapsInBounds.Proofs.A25.Spoke4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma spokeTip (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F) :
    ∀ j ∈ F, D x i j=18 := by
  have r (j : I) (hj : j ∈ F) : gap x i j ≤ 3 := by
    have n : j ≠ i := by rintro rfl;exact p.n hj
    have t := spokeLine g hu p j
    rw [ite_eq_right n,ite_eq_left hj,ite_eq_left (p.side hj),gapRev x j i] at t
    linarith only [t,sum_nonneg (s:=F) fun k _ => gapNN g j k]
  have t := spokeLine g hu p i
  rw [ite_eq_left rfl,ite_eq_right p.n,ite_eq_left p.here,show gap x i i=0 by simp [gap]] at t
  intro j hj
  have y := single_le_sum (f:=fun k => 3-gap x i k) (fun k hk => sub_nonneg.mpr (r k hk)) hj
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,p.m] at y
  have l : gap x i j=3 := by norm_num at y t; linarith! only [y,t,r j hj]
  have n : i≠j := by rintro rfl;exact p.n hj
  rw [gap,ite_eq_right n] at l;have := g i j n;omega

lemma spokeSolo (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F) (j : I) (hj : j ∈ insert i F) (v : I) :
    D x j v < 20 := by
  by_cases h : v=i
  · subst v;rcases mem_insert.mp hj with rfl|h
    · rw [Dself];decide
    rw [Dsymm,spokeTip g hu p _ h];decide
  have t := spokeLine g hu p v;rw [ite_eq_right h] at t
  have y : ∑ k ∈ F, gap x v k ≤ 3 := by
    by_cases a : v ∈ F
    · rw [ite_eq_left a,ite_eq_left (p.side a),gapRev x v i,gap,ite_eq_right (Ne.symm h),spokeTip g hu p v a] at t;omega
    rw [ite_eq_right a] at t;have := gapNN g v i;split at t <;> linarith only [t,this]
  have q : gap x v j ≤ 3 := by
    rcases mem_insert.mp hj with t0|k
    · rw [t0];have w := sum_nonneg (s:=F) fun k _ => gapNN g v k
      by_cases f : v ∈ F
      · rw [ite_eq_left f,ite_eq_left (p.side f)] at t;linarith only [w,t]
      rw [ite_eq_right f] at t;split at t <;> linarith only [w,t]
    exact (single_le_sum (f:=gap x v) (fun k _ => gapNN g v k) k).trans y
  rw [Dsymm];by_cases n : v=j
  · subst v;rw [Dself];decide
  rw [gap,ite_eq_right n] at q;omega

end A25.EvenCase