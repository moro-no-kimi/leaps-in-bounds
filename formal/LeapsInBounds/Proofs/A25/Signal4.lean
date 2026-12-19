import LeapsInBounds.Proofs.A25.Switch4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def localTone (x : Code 54) (i j k : I) (a : J) :=
  X x i a + 3*signStar x i a + 2*(X x j a+X x k a)
lemma starPM (g : Good x) (p : deg x 18 i = 5) (a : J) : signStar x i a = 1 ∨ signStar x i a = -1 := by
  unfold signStar; have := sat18 g p a; have := Xpm x i a; omega
lemma toneEven (g : Good x) (p : deg x 18 i = 5) (j k : I) (a : J) : localTone x i j k a % 2 = 0 := by
  unfold localTone; have := starPM g p a; have := Xpm x i a; omega
lemma toneEquation (g : Good x) (d : N x 18=270) (i j k : I) (n : j ≠ k) (b : deg x 14 i=0)
    (c : shell x i 16 = {j,k}) (a : J) :
    ∑ v, liftR x a v * X x i v = s x a - 4*localTone x i j k a := by
  have t0 : (∑ v, t x a v * X x i v) = ∑ u, dot x i u * X x u a := by
    simp only [t,dot,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _; ring
  have l (v : J) : liftR x a v*X x i v = t x a v*X x i v - if a=v then 52*X x i a else 0 := by
    unfold liftR diagU resid; split
    · subst v; ring
    ring
  have e (u : I) : dot x i u * X x u a = X x u a + (if i=u then 24*X x i a else 0) -
      4*(if D x i u=14 then X x u a else 0) - 8*(if D x i u=16 then X x u a else 0) -
      12*(if D x i u=18 then X x u a else 0) := by
    rw [gapLine g,gapHeavy g d]; unfold heavy E diagU
    by_cases h : i=u
    · subst u; norm_num [Dself]; ring
    rcases regularLengths g d i u with v|v|v|v|v
    · contradiction
    all_goals norm_num [v,h]
    all_goals ring
  have y : shell x i 14 = ∅ := card_eq_zero.mp (by have := shell_card x i 14; omega)
  have z : ∑ u, (if D x i u=16 then X x u a else 0) = X x j a+X x k a := by
    rw [← sum_filter,show univ.filter (fun u => D x i u=16) = _ from c]; simp [n]
  have w : ∑ u, (if D x i u=14 then X x u a else 0) = 0 := by rw [← sum_filter,show univ.filter (fun u => D x i u=14) = _ from y,sum_empty]
  simp only [l,sum_sub_distrib,t0,e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,z,w]
  unfold localTone signStar s Y vec shell; rw [sum_filter]; ring

def quiet (x : Code 54) := univ.filter fun a => ev x a = 0
def tint (x : Code 54) (a b : J) := liftR x a b / 2
lemma quietMem (x : Code 54) (a : J) : a ∈ quiet x ↔ ev x a = 0 := by simp [quiet]
lemma quietSize (x : Code 54) (k : parityCount x = 9) : ((quiet x).card:ℤ) = 16 := by
  have f (a : J) : (if ev x a=0 then (1:ℤ) else 0) = 1-ev x a := by rcases classVal x a with e|e <;> rw [e] <;> decide
  unfold quiet; rw [← sum_boole]; simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  unfold parityCount at k; omega
lemma lowCell (x : Code 54) (a : A x=36) (k : parityCount x=9) (u : J) : s x u ^ 2 = 4*ev x u := by
  have t := single_le_sum (s:=univ) (f:=fun v => s x v ^ 2 - 4*ev x v) (fun v _ => sub_nonneg.mpr (a_small54 x v)) (mem_univ u)
  rw [sum_sub_distrib,← mul_sum] at t; unfold A at a; unfold parityCount at k; have := a_small54 x u; omega
lemma neatCell (g : Good x) (d : missing x=0) (a b : J) : liftR x a b ^ 2=4*(1-ev x a-ev x b+2*ev x a*ev x b) := by
  have l := lossOne g a b; have h := (lossSize x a b).1; unfold loss at *; rw [← withinEq]; omega
lemma quietPM (g : Good x) (d : missing x=0) (a : J) (ha : a ∈ quiet x) (b : J) (hb : b ∈ quiet x) :
    tint x a b = 1 ∨ tint x a b= -1 := by
  have y := neatCell g d a b; rw [(quietMem x a).mp ha,(quietMem x b).mp hb] at y
  unfold tint; rcases le_total 0 (liftR x a b) with l|l
  · left; have : liftR x a b=2 := by nlinarith
    omega
  right; have : liftR x a b= -2 := by nlinarith
  omega
lemma quietEquation (g : Good x) (d : N x 18=270) (i j k : I) (n : j ≠ k) (b : deg x 14 i=0)
    (c : shell x i 16 = {j,k}) (m : missing x=0) (a : A x=36) (l : parityCount x=9) (u : J) (hu : u ∈ quiet x) :
    (∑ v ∈ quiet x, tint x u v * X x i v) = -2*localTone x i j k u := by
  have z (v : J) : liftR x u v*X x i v = 2*(if ev x v=0 then tint x u v*X x i v else 0) := by
    have h := neatCell g m u v; rw [(quietMem x u).mp hu] at h
    have t : liftR x u v = 2*tint x u v := by unfold tint; have := liftMod x u v; omega
    rcases classVal x v with p|p
    · rw [p,ite_eq_left rfl,t]; ring
    rw [p] at h; norm_num at h; simp [p,h]
  have t := lowCell x a l u; rw [(quietMem x u).mp hu] at t; norm_num at t
  have f := toneEquation g d i j k n b c u; simp only [z,← mul_sum,t] at f
  unfold quiet; rw [sum_filter]; omega

end A25.EvenCase