import LeapsInBounds.Proofs.A25.ShardPack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

/-- A saturated row has three or four tips outside every one-coordinate side. -/
lemma outerTips (g : Good x) (hi : i ∈ bank x a u) (d : deg x 18 i=5) :
    (∑ j ∈ (bank x a u)ᶜ, E x 18 i j)=3 ∨ (∑ j ∈ (bank x a u)ᶜ, E x 18 i j)=4 := by
  have z (j : I) : (if D x i j=18 then X x j a else 0)=u*E x 18 i j-2*u*(if j ∈ (bank x a u)ᶜ then E x 18 i j else 0) := by
    by_cases h : j ∈ bank x a u
    · simp [notMem_compl.mpr h,onBank.mp h,E]
    have t : X x j a= -u := by have := Xpm x j a;rw [onBank] at h;rw [onBank] at hi;have := Xpm x i a;omega
    rw [ite_eq_left (mem_compl.mpr h),t];unfold E;split <;> ring
  have e := sat18 g d a
  have p : Y x i a=u*5-2*u*∑ j ∈ (bank x a u)ᶜ, E x 18 i j := by
    unfold Y vec shell;rw [sum_filter];simp only [z,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter];unfold deg at d;rw [d]
  have := Xpm x i a;rw [onBank] at hi;rw [hi] at this e;rcases this with rfl|rfl <;> omega

def lightBank (x : Code 54) (a : J) (u : ℤ) : Prop :=
  ∀ i ∈ bank x a u, ∃ j ∉ bank x a u, 18 ≤ D x i j
lemma regularLight (g : Good x) (d : N x 18=270) (a : J) (u : ℤ) : lightBank x a u := by
  intro i hi;by_contra! h
  have l : (∑ j ∈ (bank x a u)ᶜ, E x 18 i j)=0 := by
    apply sum_eq_zero;intro j hj;have := h j (mem_compl.mp hj);unfold E;split <;> omega
  have := outerTips g hi (regular54 g d i).1;omega
lemma shardCap (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (t : lightBank x a u) (i : I) :
    6*w i ≤ ∑ j, w j := by
  by_cases h : i ∈ C
  · obtain ⟨j,e,z⟩ := t i (p.sub h)
    have l := single_le_sum (f:=fun v => w v*gap x j v) (fun v _ => mul_nonneg (p.nn _) (gapNN g j v)) (mem_univ i)
    have b := shardOuter g hu p e
    have r : 3 ≤ gap x j i := by
      have n : j≠i := by intro y;subst j;rw [Dself] at z;omega
      rw [gapRev];unfold gap;rw [ite_eq_right n.symm];omega
    have := mul_le_mul_of_nonneg_left r (p.nn i);omega
  rw [p.off h];have := p.mass;omega

lemma shardSum (p : shard x a u C w) : ∑ i ∈ C, w i=∑ i, w i :=
  sum_subset (subset_univ _) fun _ _ h => p.off h
lemma shardSix (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (t : lightBank x a u) :
    6 ≤ C.card ∧ (C.card=6 → ∀ i ∈ C, 6*w i=∑ j, w j) := by
  have h := sum_le_sum (s:=C) fun i _ => shardCap g hu p t i
  rw [← mul_sum,shardSum p,sum_const,nsmul_eq_mul] at h
  have lim : 6 ≤ C.card := by exact_mod_cast (le_of_mul_le_mul_right h p.mass)
  refine ⟨lim,?_⟩;intro r i hi
  have y := single_le_sum (f:=fun j => (∑ k, w k)-6*w j) (fun j _ => sub_nonneg.mpr (shardCap g hu p t j)) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,shardSum p,r] at y;have := shardCap g hu p t i;omega

end A25.EvenCase