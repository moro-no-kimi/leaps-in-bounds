import LeapsInBounds.Proofs.A25.CellTriple4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {f h : J → ℤ}
lemma rRigid (g : Good x) (p : Frame x f h) (l : rCost x f h<40) (z : leanRoot x i)
    {a b : J} (ab : a≠b) (n : remainder x f h a b≠0) :
    X x i a*X x i b = if remainder x f h a b < 0 then 1 else -1 := by
  let R := remainder x f h
  let F (v w : J) := |R v w|+X x i v*(R v w*X x i w)
  have nn (v w : J) : 0 ≤ F v w := by
    have := le_abs_self (R v w);have := neg_le_abs (R v w)
    unfold F;rcases Xpm x i v with m|m <;> rcases Xpm x i w with k|k <;> rw [m,k] <;> omega
  have sy : F b a=F a b := by unfold F R;rw [rSymm x f h b a];ring
  have t := sum_le_sum_of_subset_of_nonneg (f:=fun v => ∑ w, F v w) (subset_univ ({a,b} : Finset J))
    fun v _ _ => sum_nonneg fun w _ => nn v w
  rw [sum_pair ab] at t
  have mass : (∑ v, ∑ w, F v w)=rCost x f h+rEval x f h i := by
    simp only [F,R,rCost,rEval,sum_add_distrib,← mul_sum]
  rw [mass,rShort g p l z] at t
  have hit (v w : J) : F v w ≤ ∑ c, F v c := single_le_sum (f:=F v) (fun c _ => nn v c) (mem_univ w)
  have u : F a b < 8 := by have := hit a b;have := hit b a;omega
  have := rFour p a b;have := le_abs_self (R a b);have := neg_le_abs (R a b)
  unfold F at u;unfold R at *
  rcases Xpm x i a with m|m <;> rcases Xpm x i b with k|k <;> rw [m,k] at u ⊢ <;> split <;> omega

theorem frameCost (g : Good x) (p : Frame x f h) : 40 ≤ rCost x f h := by
  by_contra! l
  obtain ⟨a,b,c,ab,ac,bc,e,d⟩ := rWedge g p
  obtain ⟨i,z,y⟩ := flexibleTriple g ab ac bc (if remainder x f h a b < 0 then 1 else -1)
    (if remainder x f h a c < 0 then 1 else -1) (by split <;> simp) (by split <;> simp)
  exact y.elim (fun u => u (rRigid g p l z ab e)) (fun u => u (rRigid g p l z ac d))

end A25.EvenCase
