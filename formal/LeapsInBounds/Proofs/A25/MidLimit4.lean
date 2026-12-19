import LeapsInBounds.Proofs.A25.MidFive4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem no264 (g : Good x) (n : N x 18=264) : False := by
  obtain ⟨i,j,e⟩ := (midStart g n).2.2.2.2
  rcases (midTotal g n e).1 with d|d
  · exact noFour264 g n e d
  have f : D x j i=20 := by rw [Dsymm,e]
  have b : 5 ≤ deg x 14 i+deg x 14 j := by
    have := sharp20 g e d;have := flatSum g i j;have v := (isoInfo g e.ge).1 e;have z := (isoInfo g f.ge).1 f
    norm_num at v z;omega
  by_cases s : 3 ≤ deg x 14 i
  · exact noFiveMarked g n e d s
  exact noFiveMarked g n f (by omega) (by omega)
theorem cap262 (g : Good x) : N x 18 ≤ 262 := by
  have := (flatTotals g).2.2
  have := countEven x 18 (by decide);have w : N x 18≠264 := no264 g;omega

end A25.EvenCase
