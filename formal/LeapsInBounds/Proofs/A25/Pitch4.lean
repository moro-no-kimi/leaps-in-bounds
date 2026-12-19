import LeapsInBounds.Proofs.A25.Pick4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def highPitch (x : Code 54) (i : I) (a : J) : ℤ := if 24 ≤ |pulse x i a| then 1 else 0
def flatPitch (x : Code 54) (i : I) (a : J) : ℤ := if X x i a=signStar x i a then 1 else 0
lemma starAlign (g : Good x) (d : N x 18=270) (e : D x i j=16) :
    (∑ a, X x j a * signStar x i a) = -9 := by
  have l (v : I) (hv : v ∈ shell x i 18) : dot x j v=1 := by
    have u := (mem_filter.mp hv).2
    have t := noMixed g d u (.inl e) (by rintro rfl; omega)
    rw [dot_dist,Dsymm,t]; decide
  unfold signStar Y; simp only [mul_add,mul_left_comm (X x j _) (2:ℤ),sum_add_distrib,← mul_sum,rowVec]
  rw [sum_congr rfl l,sum_const,nsmul_eq_mul,shell_card,(regular54 g d i).1]
  change 2*dot x j i+_ = _; rw [dot_dist,Dsymm,e]; decide
lemma pitchCount (g : Good x) (d : N x 18=270) (i j k : I) (ne : j ≠ k) (b : deg x 14 i=0)
    (c : shell x i 16={j,k}) (v : D x j k=12) :
    (∑ a, highPitch x i a)=2 ∧ (∑ a, flatPitch x i a)=10 ∧
    ∀ a, (|pulse x i a|=0 ∨ |pulse x i a|=8 ∨ |pulse x i a|=16 ∨ |pulse x i a|=24 ∨ |pulse x i a|=32) ∧
      (|pulse x i a|=0 ∨ |pulse x i a|=16 → flatPitch x i a=1) := by
  have p := (regular54 g d i).1
  have h (a : J) : 4*highPitch x i a = 1+X x j a*signStar x i a+X x k a*signStar x i a+X x j a*X x k a ∧
      (|pulse x i a|=0 ∨ |pulse x i a|=8 ∨ |pulse x i a|=16 ∨ |pulse x i a|=24 ∨ |pulse x i a|=32) ∧
      (|pulse x i a|=0 ∨ |pulse x i a|=16 → flatPitch x i a=1) := by
    have t : pulse x i a= -4*(X x i a + 3*signStar x i a + 2*(X x j a+X x k a)) := by
      unfold pulse; rw [toneEquation g d i j k ne b c]; unfold localTone; ring
    unfold highPitch flatPitch; rw [t]
    rcases Xpm x i a with r|r <;> rcases Xpm x j a with s|s <;> rcases Xpm x k a with u|u <;>
      rcases starPM g p a with f|f <;> rw [r,s,u,f] <;> decide
  refine ⟨?_,?_,fun a => (h a).2⟩
  · have t := sum_congr (s₁:=univ) rfl (fun a _ => (h a).1)
    have e : D x i j=16 := (mem_filter.mp (show j ∈ shell x i 16 by simp [c])).2
    have f : D x i k=16 := (mem_filter.mp (show k ∈ shell x i 16 by simp [c])).2
    have z : (∑ a, X x j a*X x k a)=1 := by change dot x j k=1; rw [dot_dist,v];decide
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,starAlign g d e,starAlign g d f,z] at t;omega
  have l (v : I) (hv : v ∈ shell x i 18) : dot x i v= -11 := by rw [dot_dist,(mem_filter.mp hv).2]; decide
  have q (a : J) : 2*flatPitch x i a=1+X x i a*signStar x i a := by
    unfold flatPitch; rcases Xpm x i a with r|r <;> rcases starPM g p a with t|t <;> rw [r,t] <;> decide
  have u := sum_congr (s₁:=univ) rfl (fun a _ => q a)
  simp only [signStar,Y,mul_add,mul_left_comm (X x i _) (2:ℤ),← sq,Xsq,sum_add_distrib,rowVec,← mul_sum,
    sum_congr rfl l,sum_const,nsmul_eq_mul,shell_card,p,card_univ,Fintype.card_fin,Nat.cast_ofNat] at u;omega

end A25.EvenCase
