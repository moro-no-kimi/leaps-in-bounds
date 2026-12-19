import LeapsInBounds.Proofs.A25.MidTwin4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midPick (g : Good x) (n : N x 18=264) (e : D x i j=20) (f : J → ℤ)
    (ok : ∀ a, f a=0 ∨ (f a=1 ∧ ev x a=1)) (w : 2 ≤ ∑ a, f a) :
    ∃ a u, (u=1 ∨ u= -1) ∧ lightBank x a u ∧ (bank x a u).card=28 ∧ f a=1 ∧
      ∀ v, (v ∈ bank x a u ↔ pref x v a=1) := by
  let U := univ.filter fun a => f a=1
  have z : (∑ a, f a)=(U.card:ℤ) := by
    have p (a : J) (_ : a ∈ univ) : f a=if f a=1 then 1 else 0 := by have := ok a;split <;> omega
    rw [sum_congr rfl p,sum_boole]
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<U.card by omega)
  have y := (mem_filter.mp ha).2;have t := (mem_filter.mp hb).2
  obtain ⟨u,hu,m,p⟩ := midActive g a (by have := ok a;omega)
  obtain ⟨v,hv,s,q⟩ := midActive g b (by have := ok b;omega)
  by_cases h : lightBank x a u
  · exact ⟨a,u,hu,h,m,y,p⟩
  exact ⟨b,v,hv,by by_contra r;exact ne (midDark g n e a b u v hu hv h r),s,t,q⟩

lemma midBound (g : Good x) (n : N x 18=264) (e : D x i j=20) : deg x 14 i+deg x 14 j ≤ 7 := by
  by_cases k : parityCount x ≤ 6
  · have h := activeRange g;have z : parityCount x=5 := by omega
    have b := budget32 g;rw [z] at b;norm_num at b
    have := (midStart g n).2.2.1;have := midErase e
    have := sum_nonneg (s:=({i,j} : Finset I)ᶜ) (fun z _ => sum_nonneg (s:=({i,j} : Finset I)ᶜ) (fun v _ => eNonneg x 14 z v));omega
  let f (a : J) := ev x a-(if x i a=x j a then ev x a else 0)
  have ok (a : J) : f a=0 ∨ (f a=1 ∧ ev x a=1) := by unfold f;have := classVal x a;split <;> omega
  have y : 2 ≤ ∑ a, f a := by
    unfold f;rw [sum_sub_distrib,← sum_filter]
    change 2 ≤ parityCount x-activeSame x i j;have := activeSameBound x i j;omega
  obtain ⟨a,u,hu,l,m,t,_⟩ := midPick g n e f ok y
  have r : X x i a≠X x j a := by
    unfold f at t;unfold X;cases h : x i a <;> cases q : x j a <;> simp [h,q] at t ⊢ <;> decide
  have := Xpm x i a;have := Xpm x j a
  exact midTwin g n e hu m l (by rw [onBank,onBank];omega) (by rw [onBank,onBank];omega)
lemma midCommon (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5) :
    ∃ a u, (u=1 ∨ u= -1) ∧ lightBank x a u ∧ (bank x a u).card=28 ∧ i ∈ bank x a u ∧ j ∈ bank x a u := by
  let f (a : J) : ℤ := if pref x i a=1 ∧ pref x j a=1 then 1 else 0
  have ok (a : J) : f a=0 ∨ (f a=1 ∧ ev x a=1) := by
    have := (prefEq g i a).2;have := classVal x a;unfold f;split <;> omega
  have q (a : J) (_ : a ∈ univ) : X x i a*s x a+X x j a*s x a ≤ 4*f a := by
    have := (prefEq g i a).1;have := (prefEq g j a).1;have := classVal x a
    unfold f pref at *;split_ifs <;> omega
  have h := sum_le_sum q;rw [sum_add_distrib,← mul_sum] at h
  change H x i+H x j ≤ _ at h
  have b := midBound g n e;have t := sharp20 g e d
  have u := (isoInfo g e.ge).1 e;have v := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e])).1 (by rw [Dsymm,e])
  norm_num at u v
  obtain ⟨a,r,hr,l,m,y,p⟩ := midPick g n e f ok (by omega)
  unfold f at y;split at y
  · rename_i z;exact ⟨a,r,hr,l,m,(p i).mpr z.1,(p j).mpr z.2⟩
  contradiction

end A25.EvenCase