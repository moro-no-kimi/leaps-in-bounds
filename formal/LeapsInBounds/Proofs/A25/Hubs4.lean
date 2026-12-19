import LeapsInBounds.Proofs.A25.Deletion4
namespace A25.EvenCase
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 54}

def bSquare (x : Code 54) := ∑ i, deg x 14 i ^ 2
lemma deficitSpread (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2) (i : I) :
    spreadSum x-20*A x+1944+64*deg x 14 i*(2-deg x 16 i) ≤ 16*bSquare x+64*N x 14 := by
  have l (j : I) (_ : j ∈ univ) : H x j ^ 2-20*H x j+36+64*deg x 14 j*(2-deg x 16 j) ≤
      16*deg x 14 j ^ 2+64*deg x 14 j := by
    rw [(regular54 g d j).2.2.2]; nlinarith only [mul_nonneg (deg_nn x 16 j) (sub_nonneg.mpr (c j))]
  have t := sum_le_sum l
  have s := single_le_sum (s:=univ) (f:=fun j => 64*deg x 14 j*(2-deg x 16 j))
    (fun j _ => mul_nonneg (mul_nonneg (by decide) (deg_nn x 14 j)) (sub_nonneg.mpr (c j))) (mem_univ i)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,← mul_sum] at t
  norm_num at t; unfold spreadSum bSquare N; unfold I at *; linarith only [t,s]

lemma delArith (n h q : ℤ) (u : n ≤ 18) (t : 5 ≤ h) (a : 2*h ≤ n)
    (b : 4*q ≤ 4*(h^2+h)+(n-2*h+10)*(n-2*h)) (l : 73 ≤ q) :
    (h=8 ∧ q ≤ 78) ∨ (h=9 ∧ q ≤ 90) := by
  have e : q ≤ 2*h^2-22*h+126 := by
    nlinarith only [b,mul_nonneg (show 0 ≤ 18-n by omega) (show 0 ≤ 28+n-4*h by omega)]
  rcases (show h ≤ 7 ∨ h=8 ∨ h=9 by omega) with p|rfl|rfl
  · nlinarith only [e,l,mul_nonneg (show 0 ≤ h-5 by omega) (show 0 ≤ 7-h by omega)]
  · norm_num at e; exact .inl ⟨rfl,e⟩
  · norm_num at e; exact .inr ⟨rfl,e⟩
lemma hubImpossible (a b n v q c h : ℤ) (na : 36 ≤ a) (ma : a ≤ 92) (en : n ≤ 18) (eq : b=972-3*a-8*n)
    (g : c ≤ 2) (z : (h=8 ∧ q ≤ 78) ∨ (h=9 ∧ q ≤ 90))
    (u : v-20*a+1944+64*h*(2-c) ≤ 16*q+64*n)
    (w : 2305 ≤ v-20*a+1944 ∧ (a ≤ 48 → 1249+64*n ≤ v-20*a+1944))
    (r : 4*(-144+16*h+96*c+(18-8*c-4*h)^2) ≤ 8*b+4*(v-54*a)+a^2) : False := by
  have ce : c=2 := by rcases z with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  subst c
  rcases z with ⟨rfl,m⟩|⟨rfl,m⟩
  · have l : 48 < a := by omega
    nlinarith only [r,eq,en,m,u,mul_nonneg (show 0 ≤ a-48 by omega) (show 0 ≤ 92-a by omega)]
  nlinarith only [r,eq,en,m,u,mul_nonneg (show 0 ≤ a-36 by omega) (show 0 ≤ 92-a by omega)]

theorem forcedCenter18 (g : Good x) (d : N x 18 = 270) (b : N x 14 ≤ 18) : ∃ i, deg x 16 i = 3 := by
  by_cases k : N x 14 ≤ 14
  · exact forcedCenter g d k
  by_contra! bad
  have c (i : I) : deg x 16 i ≤ 2 := by have := bad i; have := (regular54 g d i).2.1; omega
  have cu : N x 16 ≤ 108 := by simpa [N] using (sum_le_sum (s:=univ) (fun i _ => c i))
  obtain ⟨_,ea,eb⟩ := regularTotals g d
  have lb := (columns54 g).1; have o := oddSpread g 1 (.inl rfl); norm_num at o
  have l := highSpreadArith _ _ _ _ _ (by omega : 15 ≤ N x 14) b cu ea eb lb o (globalStarCut g d 14)
  have m : 73 ≤ bSquare x := by
    have u := deficitSpread g d c 0
    have y := mul_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 64) (deg_nn x 14 0)) (sub_nonneg.mpr (c 0))
    omega
  obtain ⟨i,t⟩ : ∃ i, 5 ≤ deg x 14 i := by
    by_contra! lo
    have h := sum_le_sum (s:=univ) (fun i _ => show deg x 14 i ^ 2 ≤ 4*deg x 14 i by
      nlinarith only [mul_nonneg (deg_nn x 14 i) (show 0 ≤ 4-deg x 14 i by have := lo i; omega)])
    rw [← mul_sum] at h; unfold N at b; unfold bSquare at m; omega
  have y := deleteBound x i
  have z := delArith _ _ _ b t y.1 y.2 m
  exact hubImpossible _ _ _ (spreadSum x) _ _ _ (by omega : 36 ≤ A x) (by omega) b eb (c i) z
    (deficitSpread g d c i) l (regularCut g d i)

theorem fanOrDrop18 (bad : ¬ UpperBound 25 12 53) :
    ∃ y : Code 54, Good y ∧ 164 ≤ N y 18 ∧ N y 18 ≤ 270 ∧
      21 ≤ (∑ i, ∑ j, choiceEdge y i j) ∧
      (N y 18 < 270 ∨ 19 ≤ N y 14 ∨ ∃ i, fan y i) := by
  obtain ⟨y,g,l,u,t⟩ := reduction53 bad
  refine ⟨y,g,l,u,t,?_⟩
  by_cases d : N y 18 < 270
  · exact .inl d
  by_cases b : 19 ≤ N y 14
  · exact .inr (.inl b)
  have e : N y 18 = 270 := by omega
  obtain ⟨i,c⟩ := forcedCenter18 g e (by omega)
  have a := (regular54 g e i).1
  refine .inr (.inr ⟨i,c,a,?_⟩)
  intro j r; have p := (regular54 g e j).1
  exact ⟨p,cleanBridge g r a p c⟩
end A25.EvenCase