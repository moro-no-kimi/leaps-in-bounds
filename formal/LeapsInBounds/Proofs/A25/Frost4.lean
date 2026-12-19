import LeapsInBounds.Proofs.A25.Clip4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def toneM (x : Code 54) (a b : J) := clip x a b / 2
lemma tonePM (x : Code 54) (a : J) (ha : a ∈ quiet x) (b : J) (hb : b ∈ quiet x) :
    toneM x a b=1 ∨ toneM x a b= -1 := by
  unfold toneM clip withinCol; rw [(quietMem x a).mp ha,(quietMem x b).mp hb,ite_eq_left rfl]; split_ifs <;> decide
lemma toneDouble (x : Code 54) (a b : J) : clip x a b=2*toneM x a b := by
  unfold toneM clip withinCol; split_ifs <;> decide
lemma clipTrace (g : Good x) (m : missing x=32) (k : parityCount x=9) :
    cyc (liftR x) (liftR x) (liftR x) ≤ cyc (clip x) (clip x) (clip x)+1728 := by
  have h := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => sum_le_sum (s:=univ)
    (fun c _ => clipCell g m a b c)))
  simp only [sum_add_distrib,← mul_sum] at h
  have t := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => costEdge g 16 (by omega) (by omega) a b))
  simp only [sum_add_distrib,← sum_mul,lossTotal g] at t
  rw [sum_comm (f:=fun b a => ∑ c, liftCost x a b c)] at t
  have r := rotateThree (liftCost x); have s := rotateThree (fun a b c => liftCost x b c a)
  rw [s,r] at h; rw [m] at t
  unfold cyc; linarith only [t,h]
lemma clipMass (g : Good x) (m : missing x=32) (a0 : A x=36) (k : parityCount x=9) :
    (∑ a, ∑ b, ∑ c, 6*ev x b*(clip x c a*(s x c*s x a))) ≤ 54*(spreadSum x-52*A x+32) := by
  have p (a c : J) : 2*(clip x c a*(s x c*s x a)-liftR x c a*(s x c*s x a)) ≤ loss x c a := by
    have h := clipLoss g m c a; have y := lowCell x a0 k a; have z := lowCell x a0 k c
    have ba : |s x a| ≤ 2 := by
      rw [abs_le]; have : ev x a ≤ 1 := by have := classVal x a;omega
      constructor <;> nlinarith
    have bc : |s x c| ≤ 2 := by
      rw [abs_le]; have : ev x c ≤ 1 := by have := classVal x c;omega
      constructor <;> nlinarith
    by_cases u : ev x c=ev x a
    · simp only [withinCol,u,ite_true] at h
      rw [← sub_mul]; have l := le_abs_self ((clip x c a-liftR x c a)*(s x c*s x a))
      rw [abs_mul,abs_sub_comm,abs_mul] at l
      nlinarith only [l,h,mul_le_mul_of_nonneg_left (mul_le_mul bc ba (abs_nonneg _) (by decide)) (abs_nonneg (liftR x c a-clip x c a))]
    have t : s x a=0 ∨ s x c=0 := by
      rcases (show ev x a=0 ∨ ev x c=0 by have := classVal x a; have := classVal x c; omega) with f|f
      · left; rw [f] at y; nlinarith
      right; rw [f] at z; nlinarith
    rcases t with f|f <;> simpa [f] using (lossSize x c a).1
  have q := sum_le_sum (s:=univ) (fun c _ => sum_le_sum (s:=univ) (fun a _ => p a c))
  simp only [← mul_sum,sum_sub_distrib,lossTotal g,m] at q
  have r := spinNineMass x k
  rw [sum_comm] at r ⊢
  unfold parityCount at k; simp only [← mul_sum,← sum_mul,k] at r ⊢
  rw [sum_comm (f:=fun c a => clip x c a*(s x c*s x a)),sum_comm (f:=fun c a => liftR x c a*(s x c*s x a))] at q
  linarith only [r,q]
lemma clipSquare (x : Code 54) : 0 ≤ ∑ a, ∑ b, ∑ c,
    clip x a b * s x a * (clip x b c * s x c) := by
  rw [sum_comm]; apply sum_nonneg; intro b _
  simp_rw [clipRev x _ b]
  rw [← sum_mul_sum]; exact mul_self_nonneg _
def frost (x : Code 54) (a b c : J) := 144*same3 x a b c+6*ev x b*(clip x c a*(s x c*s x a)) -
   (18*(clip x a b*clip x b c*clip x c a)+3*(clip x a b*s x a*(clip x b c*s x c)))
lemma frostNonneg {x : Code 54} (a0 : A x=36) (k : parityCount x=9) (a b c : J) :
    0 ≤ frost x a b c := by
  have z := lowCell x a0 k; have l := clipSq x
  exact sub_nonneg.mpr (spinNineCell _ _ _ _ _ _ _ _ (classVal x a) (classVal x b) (classVal x c) (z a) (z c) (l a b) (l b c) (l c a))
lemma quietFrost  (a0 : A x=36) (k : parityCount x=9)
    (a b c : J) (ha : a ∈ quiet x) (hb : b ∈ quiet x) (hc : c ∈ quiet x) :
    frost x a b c = 288*snag (toneM x) a b c := by
  have u := (quietMem x a).mp ha; have v := (quietMem x b).mp hb; have w := (quietMem x c).mp hc
  have y := lowCell x a0 k a; rw [u] at y; norm_num at y
  have e (i j : J) : clip x i j = 2*toneM x i j := toneDouble x i j
  unfold frost same3 snag; rw [e a b,e b c,e c a,u,v,w,y]
  rcases tonePM x a ha b hb with r|r <;> rcases tonePM x b hb c hc with s|s <;>
    rcases tonePM x c hc a ha with t|t <;> simp [r,s,t]
lemma frostBound  (a0 : A x=36) (k : parityCount x=9) :
    288*(∑ a ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, snag (toneM x) a b c) ≤ ∑ a, ∑ b, ∑ c, frost x a b c := by
  have z := frostNonneg a0 k
  have y : 288*(∑ a ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, snag (toneM x) a b c) =
      ∑ a ∈ quiet x, ∑ b ∈ quiet x, ∑ c ∈ quiet x, frost x a b c := by
    simp only [mul_sum]; apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb; apply sum_congr rfl; intro c hc
    exact (quietFrost a0 k a b c ha hb hc).symm
  rw [y]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (quiet x))
    (fun a _ _ => sum_nonneg (s:=univ) (fun b _ => sum_nonneg (s:=univ) (fun c _ => z a b c))))
  apply sum_le_sum; intro a _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (quiet x)) (fun b _ _ => sum_nonneg (s:=univ) (fun c _ => z a b c)))
  apply sum_le_sum; intro b _; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => z a b c)
lemma frostTotal (g : Good x) (m : missing x=32) (a0 : A x=36) (k : parityCount x=9) (b0 : B x=656) :
    (∑ a, ∑ b, ∑ c, frost x a b c) ≤ 18*(26736+3*spreadSum x-cyc (resid x) (resid x) (resid x)) := by
  simp only [frost,sum_sub_distrib,sum_add_distrib]
  have mass := clipMass g m a0 k; rw [a0] at mass
  have z1 : (∑ a, ∑ b, ∑ c, 144*same3 x a b c) = 144*4825 := by simp only [← mul_sum,sumSame3,k]; decide
  have z2 : (∑ a, ∑ b, ∑ c, 18*(clip x a b*clip x b c*clip x c a)) = 18*cyc (clip x) (clip x) (clip x) := by simp only [cyc,mul_sum]
  have z3 : 0 ≤ (∑ a, ∑ b, ∑ c, 3*(clip x a b*s x a*(clip x b c*s x c))) := by
    simpa only [mul_sum] using (mul_nonneg (by decide : (0:ℤ) ≤ 3) (clipSquare x))
  rw [z1,z2]
  have t := cubeShift (resid x) (resRev x) 2
  have zero : (∑ i, resid x i i) = 0 := by simp [resid,tdiag]
  dsimp only at t; rw [sumResid g,b0,zero,Fintype.card_fin] at t
  change cyc (liftR x) (liftR x) (liftR x) = _ at t
  norm_num at t; linarith only [t,z3,mass,clipTrace g m k]


end A25.EvenCase