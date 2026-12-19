import LeapsInBounds.Proofs.A25.VisorLit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

def exactlyPaid (x : Code 54) (a : J) (u : ℤ) : Prop :=
  ∀ i, ch x a u i+ch x a u (mate x i) = 4*slackV x i+4*deg x 20 i+4*deg x 22 i
lemma reachTie (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u)
    (p : N x 14+(∑ v, residualD x v)<30) (q : N x 14+2*Slack x+2*N x 20+2*N x 22≤52) : exactlyPaid x a u := by
  have h := dearPack g hu l m (sixPay x a u) (cornerPay x a u) (sixNN x a u) (cornerNN g a u) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1) (fun _ _ => cornerNormal g hu l m)
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have z := offBound x a u
  unfold sixPay cornerPay at h;rw [sum_add_distrib,sum_add_distrib] at h
  have t : (∑ i, ch x a u i)=(∑ i ∈ bank x a u, surcharge x a u i) := by
    unfold ch;rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have le := fun (i : I) (_ : i ∈ univ) => cornerRow g a u i
  intro i;apply (sum_eq_sum_iff_of_le le).mp _ i (mem_univ i)
  apply le_antisymm (sum_le_sum le)
  rw [pairSum g,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,t]
  change 4*Slack x+4*N x 20+4*N x 22 ≤ 2*(∑ i ∈ bank x a u, surcharge x a u i);omega
lemma tieLow (g : Good x) (t : exactlyPaid x a u) (i : I) :
    (mate x i=i → deficit x i ≤ 1) ∧ (D x i (mate x i)=20 → 4 ≤ deg x 18 i+deg x 18 (mate x i)) := by
  have r := t i
  constructor
  · intro h
    rcases matchCases x i with ⟨m,z⟩|e
    · have := slackSolo z m
      rw [h] at r;unfold ch surcharge at r;rw [h,Dself] at r;unfold tired at r;split_ifs at r <;> omega
    rw [h,Dself] at e;omega
  intro h;have := sharedCh g a u h.ge;have := slack20 g h;omega
lemma tieLit {v : ℤ} (g : Good x) (t : exactlyPaid x a u) (p : N x 14+parityCount x<35)
    (hb : v=1 ∨ v= (-1:ℤ)) (m : (bank x b v).card=28)
    (y : ∀ i j, D x i j=22 → x i b≠x j b) : lightBank x b v := by
  by_contra z;unfold lightBank at z;push Not at z;obtain ⟨i,hi,f⟩ := z
  have r := tieLow g t i
  rcases matchCases x i with ⟨h,_⟩|e
  · have := r.1 h;unfold deficit at this;have := blindCap g (blindTip hi f);have := blockedRate g hb m hi f (by omega);omega
  have w := blockedPair g e hi f
  rcases farKind g e with d|d
  · have := (biasedFar g (show D x (mate x i) i=20 by rw [Dsymm,d])).1;omega
  exact y i _ d w.2
lemma tieCross (g : Good x) (t : exactlyPaid x a u) (e : D x i j=20) (y : x i a≠x j a) :
    deg x 18 i+deg x 18 j=5 := by
  have n := t i;rw [matchEq g e.ge] at n
  have f : 20 ≤ D x j i := by rw [Dsymm,e]
  have := slack20 g e;have := fiveTips20 g e
  have no : ¬(i ∈ bank x a u ∧ j ∈ bank x a u) := fun h => y (sameSide h.1 h.2)
  unfold ch surcharge at n;rw [matchEq g e.ge,matchEq g f,(farTired g e.ge).2,(farTired g f).2] at n
  have := deg_nn x 14 i;have := deg_nn x 14 j
  by_cases h : i ∈ bank x a u
  · have q : j ∉ bank x a u := fun z => no ⟨h,z⟩;simp only [h,q,ite_false,ite_true,and_false] at n;omega
  simp only [h,ite_false,and_false] at n;split at n <;> omega

end A25.EvenCase
