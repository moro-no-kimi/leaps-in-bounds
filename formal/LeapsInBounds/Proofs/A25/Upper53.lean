import LeapsInBounds.Proofs.A25.Narrow2484
import LeapsInBounds.Proofs.A25.Result

namespace A25
open LeapsInBounds.BinaryCode Finset
namespace EvenCase
variable {x : Code 54}

theorem no248 (g : Good x) : False := by
  rcases frame248 g with ⟨s,t⟩|⟨s,a,m,k⟩
  swap
  · exact wide248 g s a m k
  have pos : 0 ≤ N x 22 := sum_nonneg fun i _ => deg_nn x 22 i
  by_cases n : 0 < N x 22
  · obtain ⟨k,y,a,b,h,z,r,u⟩ := long248 g s t n
    have e := glassGrid g (by rw [k,y];decide)
    have f := glassPressure g e (by omega) (t:=2) (by decide) (by omega) (by omega)
    have := litLow g (by omega);omega
  obtain ⟨k,a,b,h⟩ := short248 g s t (by omega)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := (looseSum g).1
  obtain ⟨i,j,e,d⟩ := hasFive g (by omega)
  have := slimMask g e d (by omega) (by omega)
  have l := rayTotal g (by omega)
  have v : 0 ≤ ∑ i, rays x i := sum_nonneg fun i _ => sum_nonneg fun j _ => rayNN x i j
  have := (cashSides g).2.1;unfold tollRay at l;split at l <;> omega
end EvenCase

/-- An arbitrary 54-word family cannot satisfy the normalized constraints. -/
theorem exclude54 : ¬ ∃ x : Code 54, Good x := by
  rintro ⟨x,g⟩
  exact EvenCase.no248 g

/-- Unrestricted binary codes, with normalization discharged by the exact reduction. -/
theorem upper53 : LeapsInBounds.BinaryCode.UpperBound 25 12 53 :=
  upper54_of_excluded exclude54
end A25
