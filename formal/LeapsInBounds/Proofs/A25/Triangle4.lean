import LeapsInBounds.Proofs.A25.Ribbon4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v w : Fin m}

lemma hitTip (g : Good x) (p : deg x 18 i = 5) (a : J) :
    ∃ u, D x i u = 18 ∧ X x i a * ribbon x i u a ≥ 4 := by
  have l := sat18 g p a
  have ex : ∃ u, D x i u = 18 ∧ X x u a = X x i a := by
    by_contra! bad
    have r (t : Fin m) (h : t ∈ shell x i 18) : X x t a = - X x i a := by
      have := bad t (mem_filter.mp h).2
      rcases Xpm x i a with f|f <;> rcases Xpm x t a with b|b <;> omega
    have id : Y x i a = 5 * -X x i a := by
      unfold Y vec; rw [sum_congr rfl r,sum_const,nsmul_eq_mul,shell_card,p]
    rcases Xpm x i a with f|f <;> omega
  obtain ⟨u,h,r⟩ := ex
  refine ⟨u,h,?_⟩; unfold ribbon; rw [r]; rcases Xpm x i a with f|f <;> rw [f] <;> omega
lemma commonSite (x : Code m) (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16) :
    ∃ a : J, X x j a = X x i a ∧ X x k a = X x i a := by
  have z := same_meet x i j k
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (same x i j ∩ same x i k).card by omega)
  obtain ⟨b,c⟩ := mem_inter.mp ha
  refine ⟨a,?_⟩
  simp [X,(mem_filter.mp b).2.symm,(mem_filter.mp c).2.symm]

def tri (x : Code m) (i j k u v w : Fin m) (a : J) :=
  ribbon x i u a + ribbon x j v a + ribbon x k w a
lemma threeIp (b c d : J → ℤ) :
    ip (fun z => b z+c z+d z) (fun z => b z+c z+d z) =
      ip b b + ip c c + ip d d + 2*ip b c + 2*ip b d + 2*ip c d := by
  unfold ip; simp only [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro a _; ring
lemma pinned (L : J → ℤ) (a : J) (σ : ℤ) (s : σ=1 ∨ σ= -1) (t : 12 ≤ σ*L a)
    (h : ip L L ≤ 144) :
    144 ≤ ip L L ∧ ∀ f : J → ℤ, ip f L = 12*σ*f a := by
  have n (b : J) (_ : b ∈ univ) : 0 ≤ L b * L b := mul_self_nonneg _
  have z := single_le_sum n (mem_univ a)
  change L a*L a ≤ ip L L at z
  have low : 144 ≤ L a * L a := by rcases s with rfl|rfl <;> nlinarith only [t]
  have eq : L a = 12*σ := by rcases s with rfl|rfl <;> nlinarith only [t,z,h]
  have off (b : J) (_ : b ∈ univ) (ne : b ≠ a) : L b = 0 := by
    have l := sum_le_sum_of_subset_of_nonneg (f:=fun k => L k * L k) (subset_univ ({b,a} : Finset J)) (fun j hj _ => n j hj)
    simp [ne] at l; unfold ip at h; nlinarith only [h,low,l]
  refine ⟨by omega,?_⟩
  intro f; unfold ip; rw [sum_eq_single_of_mem a (mem_univ a) (fun b hb ne => by rw [off b hb ne,mul_zero]),eq]; ring

/-- The weighted sum of eighteen actual rows is supported on exactly one site. -/
theorem triangleProjection (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (r : deg x 18 k = 5)
    (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16) :
    (∀ b ∈ shell x i 18, ∀ c ∈ shell x j 18, D x b c = 12) ∧
    ∃ (a : J) (u v w : Fin m), X x j a = X x i a ∧ X x k a = X x i a ∧
      D x i u = 18 ∧ D x j v = 18 ∧ D x k w = 18 ∧
      ∀ z : J → ℤ, ip z (tri x i j k u v w) = 12*X x i a*z a := by
  obtain ⟨a,b,c⟩ := commonSite x e f h
  obtain ⟨u,du,hu⟩ := hitTip g p a; obtain ⟨v,dv,hv⟩ := hitTip g q a; obtain ⟨w,dw,hw⟩ := hitTip g r a
  rw [b] at hv; rw [c] at hw
  have s := ribbonNorm g p du; have t := ribbonNorm g q dv; have y := ribbonNorm g r dw
  have yz := ribbonCross g p q e du dv
  have z1 := (ribbonCross g p r f du dw).1; have z2 := (ribbonCross g q r h dv dw).1
  have id : ip (tri x i j k u v w) (tri x i j k u v w) = _ := threeIp (ribbon x i u) (ribbon x j v) (ribbon x k w)
  obtain ⟨lo,eq⟩ := pinned (tri x i j k u v w) a _ (Xpm x i a)
    (by unfold tri; rw [mul_add,mul_add]; omega) (by omega)
  refine ⟨?_,a,u,v,w,b,c,du,dv,dw,eq⟩
  intro o ho l hl
  have z := yz.2 o ho l hl; rw [dot_dist] at z
  have ne : o ≠ l := by rintro rfl; exact disjoint_left.mp (separate x e) ho hl
  have := g o l ne; omega
end A25.EvenCase