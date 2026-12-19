import LeapsInBounds.Proofs.A25.MidCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midErase (e : D x i j=20) :
    (∑ z ∈ ({i,j} : Finset I)ᶜ, ∑ v ∈ ({i,j} : Finset I)ᶜ, E x 14 z v)+2*(deg x 14 i+deg x 14 j)=N x 14 := by
  let U : Finset I := {i,j}
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have s : (∑ z ∈ U, deg x 14 z)=deg x 14 i+deg x 14 j := by unfold U;rw [sum_pair ne]
  have zero : (∑ z ∈ U, ∑ v ∈ U, E x 14 z v)=0 := by
    unfold U;rw [sum_pair ne,sum_pair ne,sum_pair ne];simp [E,Dself,e,show D x j i=20 by rw [Dsymm,e]]
  have w (V : Finset I) : (∑ z ∈ V, ∑ v ∈ U, E x 14 z v)+(∑ z ∈ V, ∑ v ∈ Uᶜ, E x 14 z v)=∑ z ∈ V, deg x 14 z := by
    rw [← sum_add_distrib];exact sum_congr rfl fun z _ => sum_add_sum_compl _ _
  have y : (∑ z ∈ Uᶜ, ∑ v ∈ U, E x 14 z v)=∑ v ∈ U, ∑ z ∈ Uᶜ, E x 14 v z := by
    rw [sum_comm];exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => Esymm _ _ _ _
  have t : (∑ z ∈ U, deg x 14 z)+(∑ z ∈ Uᶜ, deg x 14 z)=N x 14 := sum_add_sum_compl _ _
  have := w U;have := w Uᶜ;unfold U at *;omega
lemma midTwin (g : Good x) (n : N x 18=264) (e : D x i j=20) (hu : u=1 ∨ u= -1)
    (m : (bank x a u).card=28) (l : lightBank x a u) (h : ¬(i ∈ bank x a u ∧ j ∈ bank x a u))
    (p0 : i ∈ bank x a u ∨ j ∈ bank x a u) :
    deg x 14 i+deg x 14 j ≤ 7 := by
  let T := ({i,j} : Finset I)ᶜ
  let B := bank x a u
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have size : 25 ≤ ((Bᶜ ∩ T).card:ℤ) := by
    have r := card_union_add_card_inter Bᶜ T
    have t : (Bᶜ ∪ T).card < Fintype.card I := by
      rw [← card_univ];apply card_lt_card;refine ⟨subset_univ _,?_⟩;intro hh
      rcases p0 with hi|hj
      · have h0 := hh (mem_univ i);simp [B,T,hi] at h0
      have h0 := hh (mem_univ j);simp [B,T,hj] at h0
    have v : B.card=28 := m
    rw [card_compl,v,show T.card=54-2 by unfold T;rw [card_compl,card_pair ne];rfl] at r
    unfold I at *;rw [Fintype.card_fin] at r t;omega
  have sub (C : Finset I) (w : I → ℤ) (p : shard x a u C w) (c : C.card=6) : C ⊆ T := by
    have t := capClosed g hu p (fun z _ => shardCap g hu p l z) c
    intro z hz;apply mem_compl.mpr;intro y
    have r := t z hz;rcases (show z=i ∨ z=j by simpa using y) with rfl|rfl
    · rw [matchEq g e.ge] at r;exact h ⟨p.sub hz,p.sub r⟩
    rw [matchEq g (show 20 ≤ D x z i by rw [Dsymm,e])] at r;exact h ⟨p.sub r,p.sub hz⟩
  obtain ⟨C,D,w,v,p,q,c,d,z⟩ := twinSix g hu l m.ge
  have y := sub C w p c;have f := sub D v q d
  have r := sixCut g hu m l p c y;have t := sixCut g hu m l q d f
  have h0 : C ∪ D ⊆ B ∩ T := union_subset (subset_inter p.sub y) (subset_inter q.sub f)
  have o := sum_le_sum_of_subset_of_nonneg (f:=cutPrice x T B) h0 fun r _ _ => cutNN x T B r
  rw [sum_union z] at o
  have kk := o.trans (cutBill x T B)
  unfold B T at size kk;unfold T at t r
  have := midErase e;have := (midStart g n).2.2.2.1;have := (midTotal g n e).2.2.1;have := fiveTips20 g e;omega

end A25.EvenCase