import LeapsInBounds.Proofs.A25.GlassShape4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem no246 (g : Good x) (n : N x 18=246) : False := by
  obtain ⟨s,t,pk,v⟩ := glass246 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := looseSum g;have := glassZero g;have := (cashSides g).2.1
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  rcases v with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩
  · have a := glassShape7 g n k
    have e := glassGrid g (by rw [k];norm_num;omega)
    have y := looseBounds g (by omega);rw [k] at y
    have q := glassPressure g e pk (t:=3) (by decide) (by omega) (by omega)
    by_cases z : (∑ i, zen x i)≤1 <;> omega
  · have a := glassShape9 g n k
    have e := glassGrid g (by rw [k];norm_num;omega)
    have y := looseBounds g (by omega);rw [k] at y
    have q := glassPressure g e pk (t:=2) (by decide) (by omega) (by omega)
    by_cases z : (∑ i, zen x i)≤1 <;> omega
  · have a := glassShape11 g n k
    have e := glassGrid g (by rw [k];norm_num;omega)
    have y := looseBounds g (by omega);rw [k] at y
    have q := glassPressure g e pk (t:=2) (by decide) (by omega) (by omega)
    by_cases z : (∑ i, zen x i)≤1 <;> omega
theorem fix248 (g : Good x) : N x 18=248 := by
  have := countEven x 18 (by decide);have := rate246 g;have := cap248 g;have : N x 18≠246 := no246 g;omega

end A25.EvenCase