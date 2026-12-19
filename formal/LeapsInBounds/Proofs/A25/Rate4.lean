import LeapsInBounds.Proofs.A25.Six4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma rate20 (a b c d e f h k : ℤ)
    (n : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 3 ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (l : (1 ≤ a → c ≤ 10) ∧ (2 ≤ a → c ≤ 6) ∧ (3 ≤ a → c ≤ 3))
    (r : (1 ≤ b → d ≤ 10) ∧ (2 ≤ b → d ≤ 6) ∧ (3 ≤ b → d ≤ 3))
    (p : a+b=4 → c+d ≤ 8) (q : a+b=5 → c+d ≤ 3) (t : 6 ≤ a+b → c+d ≤ 0)
    (u : h=62-4*(e+2*c+3*a)) (v : k=62-4*(f+2*d+3*b)) (hh : -46 ≤ h) (kk : -46 ≤ k)
    (bal : a+b=4 → c+d=8 → 3*a+c=10) (dd : a+b=3 → c+d≤13) (lo : -52 ≤ h+k)
    (z : 1 ≤ 14-3*(a+b)+e+f) :
    7*((if a=0 then max 0 (-6-h) else 2*max 0 (-6-h))+(if b=0 then max 0 (-6-k) else 2*max 0 (-6-k))) + 20*(10-a-b) ≤ 100*(14-3*(a+b)+e+f) ∧
    ((if a=0 then max 0 (-6-h) else 2*max 0 (-6-h))+(if b=0 then max 0 (-6-k) else 2*max 0 (-6-k))) + 32*(10-a-b) ≤ 72*(14-3*(a+b)+e+f)+2*(h+k+12) := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

end A25.EvenCase
