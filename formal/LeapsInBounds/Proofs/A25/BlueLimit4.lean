import LeapsInBounds.Proofs.A25.BlueArith4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem no240 (g : Good x) (n : N x 18=240) : False := by
  obtain ⟨k,s,t,m,b,c,h⟩ := blue240 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := (show 0 ≤ ∑ i, zen x i from sum_nonneg fun i _ => zenNN x i)
  have := looseSum g;have a := blueAlternative g;have y := looseBounds g (by omega);rw [k] at y
  have l := blueDouble g
  rcases (show N x 22=0 ∨ N x 22=2 ∨ N x 22=4 by omega) with p|p|p <;> omega
theorem rate242 (g : Good x) : 242 ≤ N x 18 := by
  by_contra u;apply no240 g;have := countEven x 18 (by decide);have := rate240 g;omega

end A25.EvenCase
