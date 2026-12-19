import LeapsInBounds.Proofs.A25.Faint4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

noncomputable def shield (x : Code 54) (i : I) (a : J) : ℤ :=
  if mate x i=i then 2*blind x i a else if D x i (mate x i)=22 then Z x i (mate x i) a else 0
lemma shieldNN (x : Code 54) (i : I) (a : J) : 0 ≤ shield x i a := by
  have := blindNN x i a;unfold shield Z;split_ifs <;> omega
lemma shieldRow (g : Good x) (s : Slack x ≤ 2) (i : I) :
    (∑ a, shield x i a) ≤ slackV x i + 3*deg x 22 i := by
  rcases matchCases x i with ⟨m,z⟩|e
  · simp only [shield,m,ite_true,← mul_sum]
    have r := slackSolo z m;have := slackLe g i;unfold deficit at r
    have := blindCount g (i:=i) (by omega);unfold deficit at this;omega
  have ne : mate x i ≠ i := by intro t;rw [t,Dself] at e;omega
  simp only [shield,ite_eq_right ne]
  rcases farKind g e with h|h
  · simp only [h,show ¬ (20:ℤ)=22 by decide,ite_false,sum_const_zero]
    have := (slackRow g i).1;have := deg_nn x 22 i;omega
  simp only [h,ite_true,sizeZ];have := slack22 g h;omega
lemma shieldLong (g : Good x) (e : D x i j=22) (h : x i a=x j a) :
    2 ≤ ∑ v, shield x v a := by
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun v => shield x v a) (subset_univ {i,j}) (fun v _ _ => shieldNN x v a)
  rw [sum_pair n,shield,shield,matchEq g (show 20 ≤ D x i j by omega),
    matchEq g (show 20 ≤ D x j i by rw [Dsymm,e];decide)] at z
  simp only [ite_eq_right n,ite_eq_right n.symm,Dsymm x j i,e,ite_true,Z,h] at z
  omega
lemma shieldDark (g : Good x) (s : Slack x ≤ 2) (d : ¬lightBank x a u) :
    2 ≤ ∑ v, shield x v a := by
  unfold lightBank at d;push Not at d;obtain ⟨i,hi,h⟩ := d
  rcases matchCases x i with ⟨m,_⟩|e
  · have t := single_le_sum (f:=fun v => shield x v a) (fun v _ => shieldNN x v a) (mem_univ i)
    rwa [shield,ite_eq_left m,blindTip hi h,mul_one] at t
  obtain ⟨b,y⟩ := blockedPair g e hi h
  rcases farKind g e with l|l
  · have := slackPair g l;have := (biasedFar g (i:=mate x i) (j:=i) (by rw [Dsymm,l])).1;omega
  exact shieldLong g l y

/-- When all but one unit of the deficit is tied up by the matching,
    select a light majority avoiding all long agreements and an arbitrary mask. -/
lemma shieldPick (g : Good x) (s : Slack x ≤ 2) (L : Finset J)
    (h : 2*(L.card:ℤ)+Slack x+3*N x 22 < 2*parityCount x) :
    ∃ a u, (u=1 ∨ u= -1) ∧ lightBank x a u ∧ (bank x a u).card=28 ∧ a ∉ L ∧
      ∀ i j, D x i j=22 → x i a≠x j a := by
  by_contra! bad
  have q (a : J) (_ : a ∈ univ) : 2*ev x a ≤ (if a ∈ L then 2 else 0)+(∑ v, shield x v a) := by
    have := sum_nonneg (s:=univ) fun v _ => shieldNN x v a
    rcases classVal x a with z|z
    · split <;> omega
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    split
    · omega
    rename_i outside
    by_cases l : lightBank x a u
    · obtain ⟨i,j,e,t⟩ := bad a u hu l m outside;have := shieldLong g e t;omega
    have := shieldDark g s l;omega
  have t := sum_le_sum q
  rw [← mul_sum,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sum_comm] at t
  have r := sum_le_sum (s:=univ) fun v _ => shieldRow g s v
  rw [sum_add_distrib,← mul_sum] at r
  change (∑ v, ∑ a, shield x v a) ≤ Slack x+3*N x 22 at r
  unfold parityCount at h;omega

end A25.EvenCase