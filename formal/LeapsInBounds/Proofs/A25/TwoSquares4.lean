import LeapsInBounds.Proofs.A25.PulseMod4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma sqEight (v : ℤ) : v^2%8=0 ∨ v^2%8=1 ∨ v^2%8=4 := by
  rw [sq,Int.mul_emod]
  generalize h : v%8=a
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma anchoredParity (g : Good x) (a : J) (f h : J → ℤ) (sa : s x a=0)
    (fa : f a=1 ∨ f a= -1) (ha : h a=0) (d : ∀ b c, 4 ∣ remainder x f h b c)
    (y : 8 ∣ ∑ b, remainder x f h a b) : (∑ b, ∑ c, remainder x f h b c)%16=8 := by
  obtain ⟨i,z⟩ := leanRootExists g
  have t := (rootLift g z).2 a
  rw [remainderDot x f h i,sa,ha] at t
  have w (b : J) : 8 ∣ remainder x f h a b*X x i b-remainder x f h a b := by
    have := d a b;rcases Xpm x i b with m|m <;> rw [m] <;> omega
  have u := dvd_sum (s:=univ) fun b _ => w b
  rw [sum_sub_distrib] at u
  have up : 4 ∣ ip (X x i) f := by rcases fa with l|l <;> rw [l] at t <;> omega
  have hp : 16 ∣ ip (X x i) f ^2 := by rw [sq];exact mul_dvd_mul up up
  have sq := sqEight (ip (X x i) h)
  have m := remainderMass g z f h
  have k := remainderPair x f h i d
  have q : 4 ∣ ∑ b, ∑ c, remainder x f h b c := dvd_sum fun b _ => dvd_sum fun c _ => d b c
  omega

theorem noTwoSquares (g : Good x) (f h : J → ℤ) :
    ¬ (∀ a b, liftR x a b=2*(f a*f b+h a*h b)) := by
  intro p
  obtain ⟨a,l⟩ := card_pos.mp (show 0 < (zeroSites x).card by have := zeroSix g;omega)
  have sa : s x a=0 := (mem_filter.mp l).2
  have t := p a a;norm_num [liftR,diagU,resid,tdiag] at t
  have ck : (f a=1 ∨ f a= -1) ∧ h a=0 ∨ (h a=1 ∨ h a= -1) ∧ f a=0 := by
    have u : f a= -1 ∨ f a=0 ∨ f a=1 := by
      by_contra! z;rcases (show f a ≤ -2 ∨ 2 ≤ f a by omega) with m|m <;> nlinarith [sq_nonneg (h a)]
    have v : h a= -1 ∨ h a=0 ∨ h a=1 := by
      by_contra! z;rcases (show h a ≤ -2 ∨ 2 ≤ h a by omega) with m|m <;> nlinarith [sq_nonneg (f a)]
    rcases u with u|u|u <;> rcases v with v|v|v <;> rw [u,v] at t <;> norm_num at t <;> omega
  rcases ck with ⟨u,v⟩|⟨u,v⟩
  · have no := anchoredParity g a f h sa u v (by simp [remainder,p]) (by simp [remainder,p])
    simp [remainder,p] at no
  have y (b c : J) : remainder x h f b c=0 := by unfold remainder;rw [p];ring
  have no := anchoredParity g a h f sa u v (by simp [y]) (by simp [y])
  simp [y] at no

end A25.EvenCase