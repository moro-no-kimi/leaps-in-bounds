import LeapsInBounds.Proofs.A25.PlainLimit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem no244 (g : Good x) (n : N x 18=244) : False := by
  obtain ⟨s,t,m,j⟩ := plain244 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := smallCrowns g (by omega);have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have := looseSum g;have := plainZen g;have := (cashSides g).2.1
  have a := blueAlternative g;have y := looseBounds g (by omega);have l := blueDouble g
  rcases j with ⟨k,b⟩|⟨k,b⟩
  · have := plain g k (T:=16) (by omega);rw [k] at y
    rcases (show N x 22=0 ∨ N x 22=2 by omega) with h|h
    · omega
    have z : circ x=0 := by omega
    by_cases y2 : (∑ i, zen x i) ≤ 1 <;> omega
  have := plain g k (T:=18) (by omega);rw [k] at y
  rcases (show N x 22=0 ∨ N x 22=2 by omega) with h|h <;> omega
theorem rate246 (g : Good x) : 246 ≤ N x 18 := by
  by_contra u;apply no244 g;have := countEven x 18 (by decide);have := rate244 g;omega

end A25.EvenCase