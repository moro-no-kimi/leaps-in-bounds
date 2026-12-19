import LeapsInBounds.Proofs.A25.VisorLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


def high14 (x : Code 54) (v : I) : ℤ := if 3 < deg x 14 v then 1 else 0
def skipped (x : Code 54) (a : J) (u : ℤ) := ∑ v ∈ (bank x a u)ᶜ, high14 x v
def credit14 (x : Code 54) (v j : I) : ℤ := if 3 < deg x 14 j then 0 else E x 14 v j
def spare14 (x : Code 54) (a : J) (u : ℤ) (i : I) := ∑ j ∈ (bank x a u)ᶜ, credit14 x i j
def chip (b c : ℤ) := min b (max 2 (4-c))
noncomputable def costPin (x : Code 54) (a : J) (u : ℤ) (v : I) : ℤ :=
  if mate x v ∈ bank x a u then
    deg x 14 v + residualD x v + spare14 x a u v -
      (if mate x v=v then 0 else chip (deg x 14 v) (deg x 14 (mate x v))) else 0
lemma pinNN (x : Code 54) (a : J) (u : ℤ) (v : I) : 0 ≤ costPin x a u v := by
  have t : 0 ≤ spare14 x a u v := sum_nonneg fun j _ => by unfold credit14;split;exact le_rfl;exact eNonneg _ _ _ _
  have := deg_nn x 14 v;have := residualNN x v;unfold costPin chip;split_ifs <;> omega
lemma chipSum (b c : ℤ) (p : 0 ≤ b) (q : 0 ≤ c) : chip b c+chip c b = min (b+c) 4 := by
  unfold chip;omega

def halfTok (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  ∑ v ∈ (bank x a u)ᶜ, (2*E x 18 i v+E x 14 i v+credit14 x i v)
lemma pinDemand (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (l : lightBank x a u) (p : shard x a u C w) (c : C.card=6) :
    52 ≤ skipped x a u+∑ i ∈ C, halfTok x a u i := by
  have h (v : I) (hv : v ∈ (bank x a u)ᶜ) : 2 ≤ high14 x v + ∑ i ∈ C, (2*E x 18 i v+E x 14 i v+credit14 x i v) := by
    have f := mem_compl.mp hv
    have t : 1 ≤ ∑ i ∈ C, (E x 18 i v+E x 14 i v) := by
      rw [sum_congr rfl (fun z _ => by rw [Esymm x 18 z v,Esymm x 14 z v])]
      apply tokenSum g;rw [uniformLine g hu p l c,ite_eq_right (show v∉C from fun r => f (p.sub r)),ite_eq_right f]
    rw [sum_add_distrib] at t
    have := sum_nonneg (s:=C) fun i _ => eNonneg x 18 i v
    by_cases z : 3 < deg x 14 v <;> simp only [high14,credit14,z,ite_true,ite_false,sum_add_distrib,← mul_sum,sum_const_zero] <;> omega
  have y := sum_le_sum h;rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,m,sum_add_distrib,sum_comm (s:=_) (t:=C)] at y
  exact y
lemma pinRow (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (p : shard x a u C w) (c : C.card=6)
    (i : I) (hi : i ∈ C) : halfTok x a u i + halfTok x a u (mate x i) ≤ 14+ (costPin x a u i + costPin x a u (mate x i)) := by
  have keep := capClosed g hu p (fun z _ => shardCap g hu p l z) c
  have t := midSixRow g (p.sub hi) (smallBankLine g hu p l c hi)
  unfold offCost outTokens exit14 at t;rw [sum_add_distrib] at t
  have b := p.sub (keep i hi)
  rcases matchCases x i with ⟨r,_⟩|e
  · rw [r,costPin,ite_eq_left b,ite_eq_left r];unfold halfTok spare14;rw [sum_add_distrib,sum_add_distrib,← mul_sum];split at t <;> omega
  have n : mate x i≠i := by intro y;rw [y,Dself] at e;omega
  have z : deg x 18 i+deg x 18 (mate x i) ≤ 5 := by
    rcases farKind g e with d|d
    · exact fiveTips20 g d
    have := (farIso g e).2.1 d.ge;have := (farIso g (i:=mate x i) (j:=i) (by rw [Dsymm];exact e)).2.1 (by rw [Dsymm,d]);omega
  have y (k : I) : halfTok x a u k ≤ 2*deg x 18 k+deg x 14 k+spare14 x a u k := by
    unfold halfTok;rw [sum_add_distrib,sum_add_distrib,← mul_sum]
    have t (d : ℤ) : (∑ v ∈ (bank x a u)ᶜ, E x d k v) ≤ deg x d k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
    unfold spare14;have := t 14;have := t 18;omega
  unfold costPin;rw [invM g,ite_eq_left b,ite_eq_left (p.sub hi),ite_eq_right n,ite_eq_right n.symm]
  have := chipSum _ _ (deg_nn x 14 i) (deg_nn x 14 (mate x i));have := y i;have := y (mate x i)
  have := residualNN x i;have := residualNN x (mate x i);omega

lemma pinSix (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (l : lightBank x a u) (p : shard x a u C w) (c : C.card=6) :
    10-skipped x a u ≤ ∑ v ∈ C, costPin x a u v := by
  have keep := capClosed g hu p (fun z _ => shardCap g hu p l z) c
  have r := sum_le_sum (s:=C) fun i hi => pinRow g hu l p c i hi
  rw [closedSum g keep,sum_add_distrib,sum_const,nsmul_eq_mul,c,closedSum g keep] at r
  have := pinDemand g hu m l p c;omega

end A25.EvenCase
