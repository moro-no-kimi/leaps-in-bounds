import LeapsInBounds.Proofs.A25.ParityGrid4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def lowPair (n c : ℤ) := (n = 20 ∧ c = 102) ∨ (n = 22 ∧ c = 102) ∨ (n = 24 ∧ c = 102) ∨
    (n = 26 ∧ c = 102) ∨ (n = 20 ∧ c = 104)
lemma classGrid (n c a b k d : ℤ) (l : lowPair n c) (ea : a=972-8*c-4*n) (eb : b=972-3*a-8*n)
    (v : 4*k ≤ a) (w : (a-4*k)%16=0) (z : 0 ≤ d) (y : d=b-(4*k^2-100*k+1200)) :
    a+4*k ≤ 120 ∧ k ≤ 15 ∧ 25-k ≤ 15 ∧ d ≤ 56 := by
  have u : b ≤ 632 := by unfold lowPair at l; omega
  have m : 9 ≤ k ∧ k ≤ 16 := by
    constructor <;> by_contra! t
    · nlinarith only [u,y,z,mul_self_nonneg (8-k),t]
    nlinarith only [u,y,z,mul_self_nonneg (k-17),t]
  unfold lowPair at l
  rcases (show k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at * <;> omega
lemma gridArith (n c a b k d v u t : ℤ) (l : lowPair n c) (ea : a=972-8*c-4*n) (eb : b=972-3*a-8*n)
    (p : 4*k ≤ a) (w : (a-4*k)%16=0) (z : 0 ≤ d) (y : d=b-(4*k^2-100*k+1200))
    (cc : u+64*t=186624-306*a-180*b+3*v) (tc : t ≤ 24*n)
    (gg : 4*(1944+256*c-160*n+2*14*(7*a+324)-54*14^2) ≤ 54*(8*b+4*(v-54*a)+a^2))
    (nn : 8*(u+12*b+200) ≤ 64*(k^3+(25-k)^3)+6*d*(4*15+d-24)) : False := by
  have := classGrid n c a b k d l ea eb p w z y
  have f : k=11 ∨ k=13 ∨ k=15 := by unfold lowPair at l; omega
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> subst a b d <;>
    rcases f with rfl|rfl|rfl <;> norm_num at * <;> omega

theorem excludeLowPairs (g : Good x) (d : N x 18 = 270) (c : ∀ i, deg x 16 i ≤ 2) :
    ¬ lowPair (N x 14) (N x 16) := by
  intro l; obtain ⟨_,ea,eb⟩ := regularTotals g d
  obtain ⟨p,w,z⟩ := parityGrid g
  obtain ⟨a,v,u,h⟩ := classGrid _ _ _ _ _ _ l ea eb p w z rfl
  exact gridArith _ _ _ _ _ _ _ _ _ l ea eb p w z rfl (cubicIdentity g) (classTriangles g d c a)
    (globalStarCut g d 14) (nearTrace g h 15 v u)

end A25.EvenCase
