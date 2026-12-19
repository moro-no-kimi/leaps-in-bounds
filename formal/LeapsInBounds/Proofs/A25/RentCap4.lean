import LeapsInBounds.Proofs.A25.RentSmall4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma levyFour (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=4) :
    32 ≤ ∑ i ∈ C, levy x i a := by
  have t (i : I) (hi : i ∈ C) : 8 ≤ levy x i a := by
    suffices t : ∀ j ∉ bank x a u, D x i j < 18 by
      rcases matchCases x i with ⟨_,z⟩|e
      · exact (levyBlind g z (blindTip (p.sub hi) t)).1
      exact (levyInside g hu p hi t e).2.1
    intro j hj
    have n : j≠i := by rintro rfl;exact hj (p.sub hi)
    have r := single_le_sum (f:=gap x j) (fun k _ => gapNN g j k) hi
    rw [fourLine g hu p m,ite_eq_right (show j∉C from fun z => hj (p.sub z)),ite_eq_right hj,gap,ite_eq_right n] at r
    rw [Dsymm];omega
  have r := sum_le_sum t;rw [sum_const,nsmul_eq_mul,m] at r;exact r

lemma levyHeavy (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (b : (bank x a u).card ≤ 28) (hi : i ∈ C) (h : ∑ j, w j < 6*w i) :
    16 ≤ ∑ j ∈ C, levy x j a := by
  have t (j : I) (e : j ∉ bank x a u) : D x i j < 18 := by
    by_contra! z
    have l := single_le_sum (f:=fun v => w v*gap x j v) (fun v _ => mul_nonneg (p.nn _) (gapNN g j v)) (mem_univ i)
    have q := shardOuter g hu p e
    have r : 3 ≤ gap x j i := by
      have n : j≠i := by intro y;subst j;rw [Dself] at z;omega
      rw [gapRev];unfold gap;rw [ite_eq_right n.symm];omega
    have := mul_le_mul_of_nonneg_left r (p.nn i);omega
  have cut (T : Finset I) (hs : T ⊆ C) : ∑ j ∈ T, levy x j a ≤ ∑ j ∈ C, levy x j a :=
    sum_le_sum_of_subset_of_nonneg hs fun i _ _ => levyPos g i a
  rcases matchCases x i with ⟨_,z⟩|e
  · have y := blindTip (p.sub hi) t
    by_cases d : deg x 18 i=4
    · have sub : shell x i 18 ⊆ C := by
        intro j hj;have m := (mem_filter.mp hj).2
        apply inShard g hu p hi _ (by omega);by_contra n;have := t j n;omega
      have l : Spoke x a u i (shell x i 18) := ⟨by simp [shell,Dself],by have := shell_card x i 18;omega,
        p.sub hi,sub.trans p.sub,blindNorm g d y⟩
      exact le_trans (by decide : (16:ℤ) ≤ 24) ((levySpoke g hu l b).trans (cut _ (insert_subset hi sub)))
    exact ((levyBlind g z y).2 d).trans (single_le_sum (f:=fun j => levy x j a) (fun j _ => levyPos g j a) hi)
  have y := levyInside g hu p hi t e
  have n : i ≠ mate x i := by intro q;rw [← q,Dself] at e;omega
  have l := cut {i,mate x i} (insert_subset hi (singleton_subset_iff.mpr y.1))
  rw [sum_pair n] at l;omega

lemma levyCap (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) (m : C.card=6) (b : (bank x a u).card=28) :
    16 ≤ ∑ i ∈ C, levy x i a := by
  have k := capClosed g hu p l m
  have h (i : I) (hi : i ∈ C) : 2*(outTokens x a u i+outTokens x a u (mate x i)) ≤ 12+(levy x i a+levy x (mate x i) a) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · have t : outTokens x a u i ≤ 3+deg x 14 i+deficit x i := (oneTicket g z (p.sub hi) (capInner g hu p l m hi)).1
      rw [r];have := levyMin g z a;have := defPos4 g i;omega
    obtain ⟨f,q⟩ := levyClosed g e (p.sub hi) (p.sub (k i hi))
    rw [f,q];have := outLimit x a u i;have := outLimit x a u (mate x i);unfold duplex;omega
  have y := sum_le_sum h
  rw [← mul_sum,closedSum g k,sum_add_distrib,sum_const,nsmul_eq_mul,m,closedSum g k (fun i => levy x i a)] at y
  have v : ((54-(bank x a u).card : ℕ):ℤ) ≤ ∑ i ∈ C, outTokens x a u i := capToken g hu p l m
  omega

end A25.EvenCase
