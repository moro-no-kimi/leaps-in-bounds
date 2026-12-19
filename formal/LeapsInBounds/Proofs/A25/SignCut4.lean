import LeapsInBounds.Proofs.A25.Sign4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j k : I}

lemma diagEntry (g : Good x) (i : I) : entry x i i = 72 - 12*H x i - 32*score x i + H x i*H x i := by
  unfold entry; rw [dot_dist,Dself,show G2 x i i = 1350+rowEx x i by have := rowExEq g i; omega]
  unfold rowEx score; rw [rowH g]; push_cast; ring
lemma shellEntry (g : Good x) (p : deg x 18 i = 5) (u : j ∈ shell x i 18) (v : k ∈ shell x i 18) :
    72+2*H x j+2*H x k+H x j*H x k - (if k=j then 16*H x j + 32*score x j else 0) ≤ entry x j k := by
  by_cases n : j=k
  · subst k; rw [diagEntry g,ite_eq_left rfl]; linarith
  have e := (mem_filter.mp u).2; have f := (mem_filter.mp v).2
  have z := twoStep g e f n
  rw [dot_dist,starClean g i p j k e f n] at z
  rw [ite_eq_right (Ne.symm n),entry,dot_dist,starClean g i p j k e f n]; omega

def nbr (x : Code 54) (f : I → ℤ) (i : I) := ∑ j ∈ shell x i 18, f j
lemma squareEntries (g : Good x) (p : deg x 18 i = 5) :
    1800+4*nbr x (H x) i-32*nbr x (score x) i+(nbr x (H x) i)^2 ≤
    ∑ j ∈ shell x i 18, ∑ k ∈ shell x i 18, entry x j k := by
  have sz := (shell_card x i 18).trans p
  have row (j : I) (u : j ∈ shell x i 18) :
      5*(72+2*H x j)+2*nbr x (H x) i+H x j*nbr x (H x) i-(16*H x j+32*score x j) ≤
      ∑ k ∈ shell x i 18, entry x j k := by
    have t := sum_le_sum (s:=shell x i 18) (fun k v => shellEntry g p u v)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz,sum_ite_eq',ite_eq_left u] at t
    unfold nbr; linarith only [t]
  have z := sum_le_sum row
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,sz] at z
  unfold nbr at *; nlinarith only [z]
lemma starEdges (g : Good x) (p : deg x 18 i = 5) :
    10*(-36+H x i)+2*nbr x (H x) i+H x i*nbr x (H x) i ≤ ∑ j ∈ shell x i 18, entry x i j := by
  have t := sum_le_sum (s:=shell x i 18) (fun j hj => edgeLow g (mem_filter.mp hj).2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,shell_card,p] at t
  unfold nbr; linarith only [t]
/-- A modular column budget controls the simultaneous row profiles on every saturated star. -/
theorem starCut (g : Good x) (p : deg x 18 i = 5) :
    4*(612-32*H x i-128*score x i-32*nbr x (score x) i+(2*H x i+nbr x (H x) i+6)^2) ≤ capEnergy x := by
  have t := bilCap g p; rw [bilStar,diagEntry g] at t
  nlinarith only [t,squareEntries g p,starEdges g p]
lemma regularStarCut (g : Good x) (d : N x 18 = 270) (i : I) :
    4*(36+256*deg x 16 i-32*nbr x (score x) i+(2*H x i+nbr x (H x) i+6)^2) ≤ capEnergy x := by
  obtain ⟨p,_,a,b⟩ := regular54 g d i
  linarith only [a,b,starCut g p]
end A25.EvenCase