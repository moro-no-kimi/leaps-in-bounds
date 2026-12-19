import LeapsInBounds.Proofs.A25.OpenPrices4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

def blockPair (x : Code 54) (i j : I) : ℤ :=
  if deg x 18 i+deg x 18 j=0 then 2 else if deg x 18 i+deg x 18 j≤3 then 1 else 0

def darkNeed (x : Code 54) (r : ℤ) : Prop :=
    (r=1 ∧ N x 14+(∑ v, residualD x v)<30 ∧ N x 14+2*(∑ v, tired x v)<36) ∨
    (r=2 ∧ N x 14+(∑ v, residualD x v)<20) ∨
    (r=4 ∧ N x 14+(∑ v, residualD x v)<10)
lemma darkLower (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    {r : ℤ} (need : darkNeed x r) : r ≤ ∑ v ∈ bank x a u, shut x a u v := by
  rcases need with ⟨rfl,p,q⟩|b
  · have bad : ¬lightBank x a u := by intro l;have := hardPrice g hu l m;omega
    unfold lightBank at bad;push Not at bad;obtain ⟨v,hv,t⟩ := bad
    have b := single_le_sum (f:=shut x a u) (fun i _ => shutNN x a u i) hv
    rwa [shutOne t] at b
  have := sum_nonneg (s:=univ) fun v _ => residualNN x v
  obtain ⟨t,_,h,y⟩ := darkCount g hu m (by omega);omega

lemma blockPairCap (g : Good x) (e : 20 ≤ D x i j) (a : J) (u : ℤ) :
    (if i ∈ bank x a u then shut x a u i else 0)+(if j ∈ bank x a u then shut x a u j else 0) ≤
      (if x i a=x j a then blockPair x i j else 0) := by
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have f : 20 ≤ D x j i := by rw [Dsymm];exact e
  have b (v w : I) (h : 20 ≤ D x v w) :
      (if v ∈ bank x a u then shut x a u v else 0) ≤ if deg x 18 v=0 ∧ x v a=x w a then 1 else 0 := by
    split
    · rename_i hv;unfold shut;split
      · rename_i t;rw [ite_eq_left (blockedPair g h hv t)]
      split <;> decide
    split <;> decide
  have c (v w : I) (h : 20 ≤ D x v w) : deg x 18 v ≤ 3 := by
    by_contra! t;exact not_lt.mpr h (fourShort g t w)
  have t := add_le_add (b i j e) (b j i f);apply t.trans
  have := deg_nn x 18 i;have := deg_nn x 18 j;have := c i j e;have := c j i f
  unfold blockPair;by_cases t : x i a=x j a
  · simp only [t, and_true,ite_true];split_ifs <;> omega
  simp [t,Ne.symm t]

lemma openCharge (g : Good x) (e : 20 ≤ D x i j) {r : ℤ} (need : darkNeed x r) :
    r*parityCount x ≤ (∑ v ∈ ({i,j} : Finset I)ᶜ, blindMass x v) + min r (blockPair x i j)*(25-D x i j) := by
  let T : Finset I := {i,j}
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have p : 0 ≤ min r (blockPair x i j) := by unfold darkNeed at need;unfold blockPair;split_ifs <;> omega
  have h (a : J) (_ : a ∈ univ) : r*ev x a ≤ (∑ v ∈ Tᶜ, ev x a*blind x v a)+
      (if x i a=x j a then min r (blockPair x i j) else 0) := by
    have pos := sum_nonneg (s:=Tᶜ) fun v _ => (blindCell x v a).1
    rcases classVal x a with z|z
    · rw [z,mul_zero];rw [z] at pos;split <;> omega
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    let f (v : I) := if v ∈ bank x a u then shut x a u v else 0
    have cost : r ≤ ∑ v, f v := by
      unfold f;rw [← sum_filter,filter_mem_eq_inter,univ_inter];exact darkLower g hu m need
    have w : (∑ v ∈ T, f v) ≤ if x i a=x j a then blockPair x i j else 0 := by
      unfold T;rw [sum_pair ne];exact blockPairCap g e a u
    have s := sum_add_sum_compl T f
    have y (v : I) (_ : v ∈ Tᶜ) : f v ≤ ev x a*blind x v a := by
      unfold f shut;split
      · rename_i hv;split
        · rename_i t;rw [blindTip hv t,z];decide
        exact (blindCell x v a).1
      exact (blindCell x v a).1
    have := sum_le_sum y;rw [z,mul_one];rw [z] at this pos;split_ifs at w ⊢ <;> omega
  have y := sum_le_sum h;rw [← mul_sum,sum_add_distrib,sum_comm,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (min _ _)] at y
  rw [← same_size];exact y

end A25.EvenCase