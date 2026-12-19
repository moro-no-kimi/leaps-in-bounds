import LeapsInBounds.Proofs.A25.Anchor4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 54} {i j : I}

def rowEx (x : Code 54) (i : I) := -672 + 8*deg x 14 i + 48*deg x 16 i + 120*deg x 18 i +
    224*deg x 20 i + 360*deg x 22 i + 528*deg x 24 i
lemma rowExEq (g : Good x) (i : I) : G2 x i i - 1350 = rowEx x i := by
  have id (j : I) : dot x i j * dot x i j = 1 + (if i=j then 624 else 0) +
      8*E x 14 i j + 48*E x 16 i j + 120*E x 18 i j + 224*E x 20 i j + 360*E x 22 i j + 528*E x 24 i j := by
    rw [dot_dist]; by_cases h : i=j
    · subst j; norm_num [Dself,E]
    rcases lengths g i j h with a|a|a|a|a|a|a <;> norm_num [E,a,h]
  unfold G2 rowEx deg; simp only [id,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
lemma blockEntry (x : Code 54) (i j : I) (r : ℤ) :
    (∑ a, ∑ b, block x r a b * (X x i a*X x j b)) =
    r*(G2 x i j - 54*dot x i j) + H x i * H x j := by
  have e (a b : J) : block x r a b * (X x i a*X x j b) =
      r*(t x a b * (X x i a*X x j b)) - r*54*(if a=b then X x i a*X x j b else 0) +
      (X x i a*s x a)*(X x j b*s x b) := by
    unfold block resid; split <;> norm_num <;> ring
  rw [show H x i * H x j = ∑ a, ∑ b, (X x i a*s x a)*(X x j b*s x b) from sum_mul_sum _ _ _ _]
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,gramFlip,sum_ite_eq,mem_univ,ite_true]; unfold dot; ring
lemma blockFour (x : Code 54) (a b : J) : block x 2 a b % 4 = 0 := by
  have p : s x a*s x b % 4 = 0 := by
    rw [s_eq,s_eq]; norm_num
    rw [show (54-2*ones x a)*(54-2*ones x b) = 4*((27-ones x a)*(27-ones x b)) by ring]; omega
  unfold block resid; rw [t_eq]; split <;> omega
lemma blockCharge (x : Code 54) (i j : I) (a b : J) :
    4*(block x 2 a b*(X x i a*X x j b)) ≤ block x 2 a b ^ 2 := by
  have h := blockFour x a b
  have e : block x 2 a b ≤ -4 ∨ block x 2 a b = 0 ∨ 4 ≤ block x 2 a b := by omega
  rcases Xpm x i a with p|p <;> rcases Xpm x j b with q|q <;> rw [p,q] <;>
    rcases e with u|u|u <;> nlinarith only [u]

def capEnergy (x : Code 54) := 8*B x + 4*(spreadSum x-54*A x) + A x ^ 2
lemma rowPairCut (g : Good x) (i j : I) :
    4*(2*(G2 x i j - 54*dot x i j) + H x i * H x j) ≤ capEnergy x := by
  have q := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => blockCharge x i j a b))
  simp only [← mul_sum,blockEntry,blockSum g] at q
  unfold capEnergy; linarith only [q]
/-- The same modular square used for spread also pays for every individual row. -/
theorem rowCut (g : Good x) (i : I) : 4*(2*rowEx x i + H x i ^ 2) ≤ capEnergy x := by
  have q := rowPairCut g i i; rw [dot_dist,Dself] at q
  have e := rowExEq g i; nlinarith only [q,e]
lemma regularCut (g : Good x) (d : N x 18 = 270) (i : I) :
    4*(-144+16*deg x 14 i+96*deg x 16 i+(18-8*deg x 16 i-4*deg x 14 i)^2) ≤ capEnergy x := by
  have h := regular54 g d i
  have p := rowCut g i; rw [h.2.2.2] at p; unfold rowEx at p
  linarith only [p,h.1,deg_nn x 20 i,deg_nn x 22 i,deg_nn x 24 i]
/-- At the formerly surviving A=60,V=1528 profile no c=2 row has six 14-neighbors. -/
theorem excludeEscape (g : Good x) (d : N x 18 = 270) (a : A x = 60) (b : B x = 632)
    (v : spreadSum x ≤ 1528) (i : I) (c : deg x 16 i = 2) : deg x 14 i ≤ 5 := by
  by_contra! bad
  have h := regularCut g d i; unfold capEnergy at h; rw [a,b,c] at h
  nlinarith only [h,v,bad]
end A25.EvenCase