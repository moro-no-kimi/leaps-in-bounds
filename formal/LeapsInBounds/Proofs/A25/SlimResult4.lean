import LeapsInBounds.Proofs.A25.SlimLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem no242 (g : Good x) (n : N x 18=242) : False := by
  obtain ⟨s,p,m,b⟩ := slim242 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have t := freshLoose g (by omega);have := cashSides g;have := looseSum g
  have := circCap g;have := circEven g;have := smallCrowns g
  have z := slimChoice g (by omega)
  rcases (show N x 22=0 ∨ N x 22=2 by omega) with y|y <;> rcases b with k|k|k <;> omega
theorem rate244 (g : Good x) : 244 ≤ N x 18 := by
  by_contra u;apply no242 g;have := countEven x 18 (by decide);have := rate242 g;omega

end A25.EvenCase
