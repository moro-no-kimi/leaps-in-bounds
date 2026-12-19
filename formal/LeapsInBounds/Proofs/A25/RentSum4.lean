import LeapsInBounds.Proofs.A25.RentParity4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma rentRow (g : Good x) {r : ℤ} (hr : 4 ≤ r) (hk : parityCount x ≤ 3*r) (i : I) :
    ∑ a, ev x a*levy x i a ≤ r*jointWaste x i := by
  rcases matchCases x i with ⟨l,z⟩|e
  · have a := defPos4 g i;have b := deg_nn x 14 i
    apply (levySingle g z).trans
    rw [jointWaste,l,waste,solo x z]
    have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*deg x 14 i+4*deficit x i by omega)
    nlinarith only [h,a,mul_le_mul_of_nonneg_right hr a]
  have p := activeMatched g e
  have t := sum_nonneg (s:=univ) (fun a _ => mul_nonneg (show 0 ≤ ev x a by rcases classVal x a with h|h <;> omega) (levyPos g i a))
  exact p.trans (mul_le_mul_of_nonneg_right hr (by omega))
theorem rentSum (g : Good x) {r : ℤ} (hr : 4 ≤ r) (hk : parityCount x ≤ 3*r) :
    16*parityCount x ≤ r*(3*S x-(270-N x 18)) := by
  have l := sum_le_sum (s:=univ) (fun a _ => levySite g a)
  rw [← mul_sum,sum_comm] at l
  have h := l.trans (sum_le_sum fun i _ => rentRow g hr hk i)
  rw [← mul_sum,wasteSum g] at h
  unfold parityCount;linarith only [h]
lemma budget32 (g : Good x) : 2*S x+(parityCount x-11)^2 ≤ 64 := by
  have h := gridBudget g;rw [flatGrid g] at h;have := (parityGrid g).2.2;omega
theorem rate216 (g : Good x) : 216 ≤ N x 18 := by
  have h := budget32 g
  by_cases l : parityCount x ≤ 12
  · have t := rentSum g (r:=4) (by decide) (by omega)
    have b : 3*S x-4*parityCount x < 55 := by nlinarith only [h,sq_nonneg (3*parityCount x-29)]
    omega
  by_cases j : parityCount x ≤ 15
  · have t := rentSum g (r:=5) (by decide) (by omega)
    have b : S x ≤ 30 := by nlinarith only [h,show 13 ≤ parityCount x by omega]
    omega
  have t := straightRate g
  have b : 2*S x ≤ 39 := by nlinarith only [h,show 16 ≤ parityCount x by omega]
  have := parity54 g;omega

end A25.EvenCase
