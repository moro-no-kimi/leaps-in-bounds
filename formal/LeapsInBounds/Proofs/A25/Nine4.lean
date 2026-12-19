import LeapsInBounds.Proofs.A25.Tune4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma spinNineCell (α β γ m n u v w : ℤ) (h : α=0 ∨ α=1) (j : β=0 ∨ β=1) (k : γ=0 ∨ γ=1)
    (x : m^2=4*α) (z : n^2=4*γ) (a : u^2=4*(1-α-β+2*α*β)) (b : v^2=4*(1-β-γ+2*β*γ))
    (c : w^2=4*(1-γ-α+2*γ*α)) :
    18*(u*v*w)+3*(u*m*(v*n)) ≤ 144*(α*β*γ+(1-α)*(1-β)*(1-γ))+6*β*(w*(n*m)) := by
  have two (i : ℤ) (e : i^2 = 4) : i=2 ∨ i= -2 := by
    rcases le_total i 0 with y|y
    · right; nlinarith only [e,y]
    left; nlinarith only [e,y]
  rcases h with rfl|rfl <;> rcases j with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num at x z a b c ⊢ <;>
    subst_vars <;> norm_num
  all_goals rcases two _ a with rfl|rfl <;> rcases two _ b with rfl|rfl <;> rcases two _ c with rfl|rfl
  all_goals first | decide | (rcases two _ x with rfl|rfl <;> rcases two _ z with rfl|rfl <;> decide)

lemma spinNineMass (x : Code 54) (k : (∑ a, ev x a) = 9) :
    (∑ a, ∑ b, ∑ c, 6*ev x b*(liftR x c a*(s x c*s x a))) = 54*(spreadSum x-52*A x) := by
  rw [sum_comm]; simp only [← mul_sum,← sum_mul,k]
  have l : (∑ a, ∑ c, liftR x c a*(s x c*s x a)) = spreadSum x-52*A x := by
    rw [sum_comm]
    have h (a c : J) : liftR x a c*(s x a*s x c) = resid x a c*(s x a*s x c) + if a=c then 2*s x a^2 else 0 := by
      unfold liftR diagU; split
      · subst c; ring
      ring
    simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,resProject,← mul_sum,Nat.cast_ofNat]
    unfold spreadSum A; ring
  rw [l]; ring
def burn (x : Code 54) (a b c : J) := 144*same3 x a b c+6*ev x b*(liftR x c a*(s x c*s x a)) -
   (18*(liftR x a b*liftR x b c*liftR x c a)+3*(liftR x a b*s x a*(liftR x b c*s x c)))
lemma burnNonneg (g : Good x) (m : missing x=0) (a0 : A x=36) (k : parityCount x=9) (a b c : J) :
    0 ≤ burn x a b c := by
  have z := lowCell x a0 k; have l := neatCell g m
  exact sub_nonneg.mpr (spinNineCell _ _ _ _ _ _ _ _ (classVal x a) (classVal x b) (classVal x c) (z a) (z c) (l a b) (l b c) (l c a))
lemma quietBurn (g : Good x) (m : missing x=0) (a0 : A x=36) (k : parityCount x=9)
    (a b c : J) (ha : a ∈ quiet x) (hb : b ∈ quiet x) (hc : c ∈ quiet x) :
    burn x a b c = 288*snag (tint x) a b c := by
  have u := (quietMem x a).mp ha; have v := (quietMem x b).mp hb; have w := (quietMem x c).mp hc
  have y := lowCell x a0 k a; rw [u] at y; norm_num at y
  have e (i j : J) : liftR x i j = 2*tint x i j := by unfold tint; have := liftMod x i j; omega
  unfold burn same3 snag; rw [e a b,e b c,e c a,u,v,w,y]
  rcases quietPM g m a ha b hb with r|r <;> rcases quietPM g m b hb c hc with s|s <;>
    rcases quietPM g m c hc a ha with t|t <;> simp [r,s,t]
lemma burnBound (g : Good x) (m : missing x=0) (a0 : A x=36) (k : parityCount x=9) :
    288*(∑ a ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, snag (tint x) a b c) ≤ ∑ a, ∑ b, ∑ c, burn x a b c := by
  have z := burnNonneg g m a0 k
  have y : 288*(∑ a ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, snag (tint x) a b c) =
      ∑ a ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, burn x a b c := by
    simp only [mul_sum]; apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb; apply sum_congr rfl; intro c hc
    exact (quietBurn g m a0 k a b c ha hb hc).symm
  rw [y]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (quiet x))
    (fun a _ _ => sum_nonneg (s:=univ) (fun b _ => sum_nonneg (s:=univ) (fun c _ => z a b c))))
  apply sum_le_sum; intro a _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (quiet x)) (fun b _ _ => sum_nonneg (s:=univ) (fun c _ => z a b c)))
  apply sum_le_sum; intro b _; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => z a b c)
lemma burnTotal (g : Good x) (a0 : A x=36) (k : parityCount x=9) (b0 : B x=624) :
    (∑ a, ∑ b, ∑ c, burn x a b c) ≤ 18*(25296+3*spreadSum x-cyc (resid x) (resid x) (resid x)) := by
  simp only [burn,sum_sub_distrib,sum_add_distrib]
  rw [spinNineMass x k,a0]
  have z1 : (∑ a, ∑ b, ∑ c, 144*same3 x a b c) = 144*4825 := by simp only [← mul_sum,sumSame3,k]; decide
  have z2 : (∑ a, ∑ b, ∑ c, 18*(liftR x a b*liftR x b c*liftR x c a)) = 18*cyc (liftR x) (liftR x) (liftR x) := by simp only [cyc,mul_sum]
  have z3 : 0 ≤ (∑ a, ∑ b, ∑ c, 3*(liftR x a b*s x a*(liftR x b c*s x c))) := by
    simpa only [mul_sum] using (mul_nonneg (by decide : (0:ℤ) ≤ 3) (spinSquare x))
  rw [z1,z2]
  have t := cubeShift (resid x) (resRev x) 2
  have zero : (∑ i, resid x i i) = 0 := by simp [resid,tdiag]
  dsimp only at t; rw [sumResid g,b0,zero,Fintype.card_fin] at t
  change cyc (liftR x) (liftR x) (liftR x) = _ at t
  norm_num at t; linarith only [t,z3]

end A25.EvenCase
