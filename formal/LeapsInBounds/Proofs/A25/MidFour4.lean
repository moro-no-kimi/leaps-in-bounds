import LeapsInBounds.Proofs.A25.MidLight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midActive (g : Good x) (a : J) (t : ev x a=1) :
    ∃ u, (u=1 ∨ u= -1) ∧ (bank x a u).card=28 ∧ ∀ i, (i ∈ bank x a u ↔ pref x i a=1) := by
  obtain ⟨u,hu,b⟩ := oddSite x a t
  have ub := allBanks g a hu
  have z : u*s x a=2 := by have := bankSize x a hu;rcases hu with rfl|rfl <;> norm_num at * <;> omega
  refine ⟨u,hu,le_antisymm (allBanks g a hu) b,?_⟩;intro i
  rw [onBank,pref];rcases hu with rfl|rfl <;> rcases Xpm x i a with h|h <;> rw [h] <;> norm_num at * <;> omega
lemma midFourLight (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4)
    (a : J) (u : ℤ) (hu : u=1 ∨ u= -1) : lightBank x a u := by
  by_contra t;obtain ⟨v,hv,y,_⟩ := midMask g n e a u hu t
  have l := single_le_sum (f:=deficit x) (fun r _ => defPos4 g r) hv
  rw [(midTotal g n e).2.1] at l;unfold deficit at l;omega
lemma midFourPrice (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (P : I → ℤ) (pn : ∀ i, 0 ≤ P i)
    (six : ∀ C, groupSix x a u C → 10 ≤ ∑ i ∈ C, P i) : 30 ≤ ∑ i ∈ bank x a u, P i := by
  have l := midFourLight g n e d a u hu
  have h := midPack g hu l m P (midPay x a u) pn (midNN x a u) six (fun _ _ => midNormal g hu l m (midLow g n e (.inl d)))
  have z := (midTotal g n e).2.2.2
  have v := sum_le_sum_of_subset_of_nonneg (f:=tired x) (subset_univ (bank x a u)) (fun i _ _ => tiredNN x i)
  have w := (midStart g n).2.2.2.1;have := offBound x a u
  unfold midPay at h;rw [sum_add_distrib,← mul_sum] at h;omega
lemma midFourInside (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) :
    (∑ z ∈ bank x a u, offCost x a u z)=30 ∧ N x 14=30 ∧ (i ∈ bank x a u → deg x 14 i=0) := by
  have l := midFourLight g n e d a u hu
  have opt : (∑ z ∈ bank x a u, residualD x z) ≤ 0 := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
    have := (midTotal g n e).2.2.1;omega
  have z := midFourPrice g n e d hu m (sixPay x a u) (sixNN x a u) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1)
  unfold sixPay at z;rw [sum_add_distrib] at z
  have := offBound x a u;have := (midStart g n).2.2.2.1
  refine ⟨by omega,by omega,?_⟩;intro hi;by_contra t
  let P (v : I) := sixPay x a u v-(if i=v then 1 else 0)
  have pn (v : I) : 0 ≤ P v := by
    unfold P;split
    · subst v;have := deg_nn x 14 i;have := (exitPos x a u i).1;have := residualNN x i;unfold sixPay offCost;omega
    exact sub_nonneg.mpr (sixNN x a u v)
  have h (C : Finset I) (hc : groupSix x a u C) : 10 ≤ ∑ v ∈ C, P v := by
    obtain ⟨c,w,p⟩ := hc
    have y := (midSix g hu p l c m).2
    have r := sum_le_sum (s:=C) fun v _ => show (if i=v then (1:ℤ) else 0) ≤ (if deg x 18 v ≤ 3 then 1 else 0) by
      have := (biasedFar g e).1;split_ifs <;> subst_vars <;> omega
    unfold P;rw [sum_sub_distrib];omega
  have f := midFourPrice g n e d hu m P pn h
  unfold P sixPay at f;rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left hi] at f;omega

end A25.EvenCase