import LeapsInBounds.Proofs.A25.PulsePrice4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def markAt (f : J → ℤ) (a v : J) : ℤ := if v=a then f a else 0
/-- Two signed blocks, with one edge reversed in the active block, in the gauge
where the signed column sums reverse at the endpoints. The other sites need not be ordered. -/
structure OneFault (x : Code 54) (a b : J) (f h : J → ℤ) : Prop where
  ne : a ≠ b
  left : f a=1 ∨ f a= -1
  right : f b=1 ∨ f b= -1
  za : h a=0
  zb : h b=0
  orth : ip f h=0
  sizes : ip f f+ip h h=25
  sums : ∀ v, s x v=2*f v-4*markAt f a v-4*markAt f b v
  lift : ∀ v w, liftR x v w=2*f v*f w+2*h v*h w-4*markAt f a v*markAt f b w-4*markAt f b v*markAt f a w

variable {a b : J} {f h : J → ℤ}
lemma markLine (f z : J → ℤ) (a : J) : ip z (markAt f a)=f a*z a := by
  simp [ip,markAt,mul_ite,mul_comm]
lemma faultCell (g : Good x) (p : OneFault x a b f h) :
    ∃ i, leanRoot x i ∧ f a*X x i a+f b*X x i b≠ -2 := by
  apply edgeCell g a b _ _ p.left p.right
  · rw [p.sums];simp [markAt,p.ne];ring
  · rw [p.sums];simp [markAt,Ne.symm p.ne];ring
  have t := p.lift a b
  simp [liftR,diagU,resid,p.ne,Ne.symm p.ne,p.za,markAt] at t
  linarith only [t]
lemma faultH (p : OneFault x a b f h) (i : I) :
    H x i=2*ip (X x i) f-4*(f a*X x i a+f b*X x i b) := by
  rw [← markLine f (X x i) a,← markLine f (X x i) b]
  unfold H ip;simp only [p.sums,mul_sum,← sum_sub_distrib,← sum_add_distrib];apply sum_congr rfl;intro v _;ring
lemma faultPulse (p : OneFault x a b f h) (i : I) (z : J → ℤ) :
    ip z (pulse x i) = 2*((ip (X x i) f-1)*ip z f+ip (X x i) h*ip z h+
      2*(1-f b*X x i b)*(f a*z a)+2*(1-f a*X x i a)*(f b*z b)) := by
  have row (v : J) : (∑ w, liftR x v w*X x i w)=2*f v*ip (X x i) f+2*h v*ip (X x i) h-
       4*markAt f a v*(f b*X x i b)-4*markAt f b v*(f a*X x i a) := by
    rw [← markLine f (X x i) b,← markLine f (X x i) a];unfold ip
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib];apply sum_congr rfl;intro w _;rw [p.lift];ring
  rw [← markLine f z a,← markLine f z b]
  generalize r : ip (X x i) f=c at row ⊢
  generalize l : ip (X x i) h=d at row ⊢
  unfold ip pulse;simp only [row,p.sums,mul_sum,← sum_add_distrib];apply sum_congr rfl;intro v _;ring

end A25.EvenCase
