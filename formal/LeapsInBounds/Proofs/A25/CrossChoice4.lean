import LeapsInBounds.Proofs.A25.HardCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma crossChoice (g : Good x) (e : 20 ≤ D x i j) (hu : u=1 ∨ u= -1)
    (m : (bank x a u).card=28) (l : lightBank x a u) (h : ¬(i ∈ bank x a u ∧ j ∈ bank x a u))
    (p0 : i ∈ bank x a u ∨ j ∈ bank x a u) :
    24+2*(deg x 14 i+deg x 14 j) ≤ N x 14+(∑ v, residualD x v) ∨ 36 ≤ N x 14+2*(∑ v ∈ bank x a u, tired x v) := by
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
    · rw [matchEq g e] at r;exact h ⟨p.sub hz,p.sub r⟩
    rw [matchEq g (show 20 ≤ D x z i by rw [Dsymm];exact e)] at r;exact h ⟨p.sub r,p.sub hz⟩
  let P (v : I) := if v ∈ T then cutPrice x T B v else 0
  have pn (v : I) : 0 ≤ P v := by unfold P;split;exact cutNN _ _ _ _;exact le_refl _
  have six (C : Finset I) (hc : groupSix x a u C) : 8 ≤ ∑ v ∈ C, P v := by
    obtain ⟨c,w,p⟩ := hc
    have y := sub C w p c
    have z := sixCut g hu m l p c y
    unfold P;rw [sum_congr rfl (fun v hv => ite_eq_left (y hv))]
    unfold B at size ⊢;change 8 ≤ ∑ z ∈ C, cutPrice x T (bank x a u) z;omega
  have h0 := cutPack g hu l m P (midPay x a u) pn (midNN x a u) six (fun _ _ => hardNormal g hu l m)
  have q : (∑ v ∈ B, P v) ≤ (∑ z ∈ T, ∑ v ∈ T, E x 14 z v)+(∑ z, residualD x z) := by
    unfold P;rw [← sum_filter,filter_mem_eq_inter];exact cutBill _ _ _
  have := farErase e;have := offBound x a u
  unfold B T at q;unfold midPay at h0;rw [sum_add_distrib,← mul_sum] at h0;omega

lemma crossSite (g : Good x) (e : 22 ≤ D x i j) :
    ∃ a u, (u=1 ∨ u= -1) ∧ (bank x a u).card=28 ∧
      ¬(i ∈ bank x a u ∧ j ∈ bank x a u) ∧ (i ∈ bank x a u ∨ j ∈ bank x a u) := by
  have y : ∃ a, ev x a=1 ∧ x i a≠x j a := by
    by_contra! bad
    have h : parityCount x=activeSame x i j := by
      unfold activeSame same;rw [sum_filter];apply sum_congr rfl;intro a _
      rcases classVal x a with r|r
      · rw [r];split <;> rfl
      rw [ite_eq_left (bad a r)]
    have := activeSameBound x i j;have := activeRange g;omega
  obtain ⟨a,h,t⟩ := y
  obtain ⟨u,hu,m,_⟩ := midActive g a h
  have r : X x i a≠X x j a := by
    unfold X;cases h : x i a <;> cases q : x j a <;> simp [h,q] at t ⊢ <;> decide
  have := Xpm x i a;have := Xpm x j a
  exact ⟨a,u,hu,m,by rw [onBank,onBank];omega,by rw [onBank,onBank];omega⟩

end A25.EvenCase