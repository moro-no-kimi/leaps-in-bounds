import LeapsInBounds.Proofs.A25.GlassResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma slimSavedCross (g : Good x) (e : 20 ≤ D x i j) (hu : u=1 ∨ u= -1)
    (m : (bank x a u).card=28) (l : lightBank x a u) (h : ¬(i ∈ bank x a u ∧ j ∈ bank x a u))
    (p0 : i ∈ bank x a u ∨ j ∈ bank x a u) :
    24 ≤ (∑ v ∈ bank x a u ∩ ({i,j} : Finset I)ᶜ, savedCut x ({i,j} : Finset I)ᶜ (bank x a u) v) ∨
      52 ≤ N x 14+4*(∑ r, residualD x r)+2*Loose x+2*N x 20+2*N x 22 := by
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
  let P (v : I) := if v ∈ T then savedCut x T B v else 0
  have pn (v : I) : 0 ≤ P v := by unfold P;split;exact le_max_left _ _;exact le_refl _
  have six (C : Finset I) (hc : groupSix x a u C) : 8 ≤ ∑ v ∈ C, P v := by
    obtain ⟨c,w,p⟩ := hc
    have y := sub C w p c
    have z := savedSix g hu m l p c y
    unfold P;rw [sum_congr rfl (fun v hv => ite_eq_left (y hv))]
    unfold B at size ⊢;change 8 ≤ ∑ z ∈ C, savedCut x T (bank x a u) z;omega
  have h0 := richPack g hu l m P (bluePay x a u) pn (fun v => (bluePos g a u v).2.2.1) six (fun _ _ => blueNormal g hu l m)
  rcases h0 with h0|h0
  · left;unfold P at h0;rw [← sum_filter,filter_mem_eq_inter] at h0;exact h0
  exact .inr (h0.trans (slimTotal g a u))

lemma slimCross (g : Good x) (e : 20 ≤ D x i j) (d : 5 ≤ deg x 14 i+deg x 14 j)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u) (z : x i a≠x j a) :
    34 ≤ N x 14+(∑ v, residualD x v) ∨ 52 ≤ N x 14+4*(∑ r, residualD x r)+2*Loose x+2*N x 20+2*N x 22 := by
  have y : X x i a≠X x j a := by
    unfold X;cases h : x i a <;> cases q : x j a <;> simp [h,q] at z ⊢ <;> decide
  have := Xpm x i a;have := Xpm x j a
  
  have n : ¬(i ∈ bank x a u ∧ j ∈ bank x a u) := by rw [onBank,onBank];omega
  rcases slimSavedCross g e hu m l n (by rw [onBank,onBank];omega) with r|r
  · left
    let T := ({i,j} : Finset I)ᶜ
    change 24 ≤ ∑ v ∈ bank x a u ∩ T, savedCut x T (bank x a u) v at r
    have hi := cutBill x T (bank x a u)
    have le := sum_le_sum (s:=bank x a u ∩ T) fun k _ => savedBound x T (bank x a u) k
    have t : (∑ z ∈ T, ∑ v ∈ T, E x 14 z v)+2*(deg x 14 i+deg x 14 j)=N x 14 := farErase e
    omega
  exact .inr r
lemma slimMask (g : Good x) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5)
    (p : N x 14+(∑ i, residualD x i)<34)
    (q : N x 14+4*(∑ i, residualD x i)+2*Loose x+2*N x 20+2*N x 22<52) :
    2*parityCount x ≤ 10+2*((∑ i, rays x i)+5*(∑ i, zen x i))+3*N x 22 := by
  have l (a : J) (_ : a ∈ univ) : 2*ev x a ≤ 2*Z x i j a+∑ v, visor x 1 v a := by
    have := sum_nonneg (s:=univ) fun v _ => visorNN x (by decide : (0:ℤ) ≤ 1) v a
    have z : 0 ≤ Z x i j a := by unfold Z;split <;> decide
    rcases classVal x a with t|t
    · omega
    obtain ⟨u,hu,m,_⟩ := midActive g a t
    by_cases h : lightBank x a u
    · have y : x i a=x j a := by by_contra f;have := slimCross g e.ge (fivePrice g e d) hu m h f;omega
      rw [Z,ite_eq_left y];omega
    have := visorDark g hu m h;omega
  have h := sum_le_sum l;rw [← mul_sum,sum_add_distrib,← mul_sum,sizeZ,e,visorTotal g] at h
  unfold parityCount;omega

end A25.EvenCase
