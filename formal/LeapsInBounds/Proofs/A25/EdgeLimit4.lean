import LeapsInBounds.Proofs.A25.EdgeRay4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma fundsFloor (m l t : ℤ) (lo : t ≤ m) (hi : m ≤ l-t) : t*(l-t) ≤ m*(l-m) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem no236 (g : Good x) (a : N x 18=236) : False := by
  obtain ⟨h,v,w,_⟩ := (edgeLimits g).2 a
  have y := countEven x 22 (by decide)
  have z := countEven x 20 (by decide)
  have t : 0 ≤ N x 20 := sum_nonneg fun i _ => deg_nn x 20 i
  have q := (flatTotals g).1
  obtain ⟨u,o,m,r⟩ := fundsBounds g
  rcases h with ⟨k,s⟩|⟨k,s⟩
  · have p : TariffPlan (parityCount x) 30 117 104 := by simp [TariffPlan,k]
    have b := rayPressure g p 5
    have c := rayPressure g p 4
    rw [k,s,a] at b c
    norm_num at b c
    rcases (show N x 22=4 ∨ N x 22=6 by omega) with e|e
    · have := fundsFloor (funds x) 30 2 (by omega) (by omega)
      omega
    have n : N x 20=0 := by omega
    have h₁ := fundsFloor (funds x) 30 12 (by omega) (by omega)
    have h₂ := fundsFloor (funds x) 30 14 (by omega) (by omega)
    omega
  · have p : TariffPlan (parityCount x) 32 145 103 := by simp [TariffPlan,k]
    have b := rayPressure g p 5
    have c := rayPressure g p 4
    rw [k,s,a] at b c
    norm_num at b c
    rcases (show N x 22=4 ∨ N x 22=6 by omega) with e|e
    · have := fundsFloor (funds x) 32 2 (by omega) (by omega)
      omega
    have n : N x 20=0 := by omega
    have h₁ := fundsFloor (funds x) 32 12 (by omega) (by omega)
    have h₂ := fundsFloor (funds x) 32 13 (by omega) (by omega)
    omega

theorem rate238 (g : Good x) : 238 ≤ N x 18 := by
  have := (edgeLimits g).1;have := countEven x 18 (by decide);have b : N x 18≠236 := no236 g;omega

end A25.EvenCase
