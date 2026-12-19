import LeapsInBounds.Proofs.A25.TwoSquares4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def splitSite (f h : J → ℤ) (a : J) : Prop :=
  ((f a=1 ∨ f a= -1) ∧ h a=0) ∨ (f a=0 ∧ (h a=1 ∨ h a= -1))
structure Frame (x : Code 54) (f h : J → ℤ) : Prop where
  sites : ∀ a, splitSite f h a
  active : ∀ a, s x a=2*h a
  pivot : ∃ a, (f a=1 ∨ f a= -1) ∧ 8 ∣ ∑ b, remainder x f h a b

def rCost (x : Code 54) (f h : J → ℤ) := ∑ a, ∑ b, |remainder x f h a b|
def rEval (x : Code 54) (f h : J → ℤ) (i : I) := ∑ a, X x i a*(∑ b, remainder x f h a b*X x i b)
variable {f h : J → ℤ}
lemma rSymm (x : Code 54) (f h : J → ℤ) (a b : J) : remainder x f h a b=remainder x f h b a := by
  unfold remainder;rw [liftRev];ring
lemma rDiag (p : Frame x f h) (a : J) : remainder x f h a a=0 := by
  norm_num [remainder,liftR,resid,diagU,tdiag]
  rcases p.sites a with ⟨u|u,v⟩|⟨u,v|v⟩ <;> rw [u,v] <;> decide
lemma rFour (p : Frame x f h) (a b : J) : 4 ∣ remainder x f h a b := by
  have e (v : J) : ev x v=h v*h v := by
    have y := p.active v;rw [s_eq] at y;norm_num at y
    unfold ev;rcases p.sites v with ⟨_,l⟩|⟨_,l|l⟩ <;> rw [l] at y ⊢ <;> omega
  have z := liftMod x a b;rw [withinEq,e,e] at z
  unfold remainder
  rcases p.sites a with ⟨u|u,v⟩|⟨u,v|v⟩ <;> rcases p.sites b with ⟨w|w,y⟩|⟨w,y|y⟩ <;>
    rw [u,v,w,y] <;> rw [v,y] at z <;> norm_num at z ⊢ <;> omega
lemma rBound (p : Frame x f h) (a b : J) (ab : a≠b) : |t x a b| ≤ |remainder x f h a b|+2 := by
  have l := le_abs_self (remainder x f h a b)
  have n := neg_le_abs (remainder x f h a b)
  generalize |remainder x f h a b|=k at l n ⊢
  rw [abs_le];simp only [remainder,liftR,resid,diagU,ite_eq_right ab] at l n
  rcases p.sites a with ⟨u|u,v⟩|⟨u,v|v⟩ <;> rcases p.sites b with ⟨w|w,y⟩|⟨w,y|y⟩ <;>
    rw [u,v,w,y] at l n <;> norm_num at l n <;> omega
lemma rActive (g : Good x) (p : Frame x f h) (z : leanRoot x i) : ip (X x i) h=9-4*deg x 16 i := by
  have m := (leanRootFacts g z).2.2.1
  have u : H x i=2*ip (X x i) h := by
    unfold H ip;rw [mul_sum];apply sum_congr rfl;intro a _;rw [p.active];ring
  omega
lemma rQuiet (g : Good x) (p : Frame x f h) (z : leanRoot x i) : 4 ∣ ip (X x i) f := by
  obtain ⟨a,fa,y⟩ := p.pivot
  have ha : h a=0 := by rcases p.sites a with l|l <;> omega
  have t := (rootLift g z).2 a
  rw [remainderDot x f h i,p.active,ha] at t
  have w (b : J) : 8 ∣ remainder x f h a b*X x i b-remainder x f h a b := by
    have := rFour p a b;rcases Xpm x i b with m|m <;> rw [m] <;> omega
  have u := dvd_sum (s:=univ) fun b _ => w b
  rw [sum_sub_distrib] at u
  rcases fa with l|l <;> rw [l] at t <;> omega
lemma rRow (g : Good x) (p : Frame x f h) (a : J) : 8 ∣ ∑ b, remainder x f h a b := by
  obtain ⟨i,z⟩ := leanRootExists g
  have t := (rootLift g z).2 a
  rw [remainderDot x f h i,p.active,rActive g p z] at t
  have w (b : J) : 8 ∣ remainder x f h a b*X x i b-remainder x f h a b := by
    have := rFour p a b;rcases Xpm x i b with m|m <;> rw [m] <;> omega
  have u := dvd_sum (s:=univ) fun b _ => w b
  rw [sum_sub_distrib] at u
  have := rQuiet g p z
  rcases p.sites a with ⟨l|l,r⟩|⟨l,r|r⟩ <;> rw [l,r] at t <;> omega

end A25.EvenCase