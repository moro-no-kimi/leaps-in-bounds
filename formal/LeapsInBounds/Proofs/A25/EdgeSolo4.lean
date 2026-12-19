import LeapsInBounds.Proofs.A25.EdgeGain4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {K L R Z : ℤ}
def TariffPlan (K L R Z : ℤ) : Prop :=
  (K=9 ∧ L=30 ∧ R=117 ∧ Z=104) ∨
  (K=11 ∧ L=32 ∧ R=145 ∧ Z=103) ∨
  (K=13 ∧ L=30 ∧ R=111 ∧ Z=0)

lemma shadeSolo (g : Good x) (z : ∀ j, D x i j<20) :
    fares x i ≤ seats x i*(2*deg x 14 i+2*deficit x i)+
      6*(if 1 ≤ deficit x i ∧ deficit x i ≤ 3 then 1 else 0) := by
  have y (a : J) (_ : a ∈ univ) : pref x i a*tariff x i a ≤ pref x i a*(2*deg x 14 i+2*deficit x i)+6*shade x i a := by
    rw [tariffSolo z,soloFare];have := shadeNN x i a;unfold pref;split <;> omega
  have h := sum_le_sum y;rw [sum_add_distrib,← sum_mul,← mul_sum] at h
  have t : (∑ a, shade x i a) ≤ if 1 ≤ deficit x i ∧ deficit x i ≤ 3 then 1 else 0 := by
    by_cases d : 2 ≤ deg x 18 i
    · have v : (∑ a, shade x i a) ≤ 1 := by simpa [shade,d] using blindOne g d
      have y := shadeBudget g i;unfold leaf at y;unfold deficit at *;split_ifs <;> omega
    simp [shade,d];split <;> decide
  exact h.trans (add_le_add le_rfl (by omega))

lemma soloScale (p : TariffPlan K L R Z) (b d a h : ℤ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hd' : d ≤ 5) (ha : a ≤ K) (hh : 4*a=2*K+h) (hz : h ≤ 18+12*d-4*b) :
    let w := min b 2
    28*(a*(2*b+2*d)+6*(if 1 ≤ d ∧ d ≤ 3 then 1 else 0))+R*d+L*w ≤
      (28*K+76+L)*(3*d+b)+(10*w*h-24*w^2+4*((2*w-1)*b)) := by
  dsimp only
  have qb : (if 1 ≤ d ∧ d ≤ 3 then (1:ℤ) else 0) ≤ d := by split <;> omega
  by_cases sb : b < 2
  · rw [min_eq_left (by omega : b ≤ 2)]
    have h0 := mul_nonneg (sub_nonneg.mpr ha) hd
    rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;>
      linarith only [h0,ha,hh,hz,hd,qb]
  rw [min_eq_right (by omega : 2 ≤ b)]
  have h0 := mul_nonneg (show 0 ≤ 56*(b+d)-80 by omega) (show 0 ≤ 18+12*d-4*b-h by omega)
  by_cases sm : d ≤ 1
  · rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> norm_num <;>
      nlinarith only [h0,hh,sb,mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ b-2 by omega),sq_nonneg (b-3)]
  have k0 := mul_nonneg (show 0 ≤ 56*(b+d)-80 by omega) (sub_nonneg.mpr ha)
  by_cases n : b+d < 6
  · rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      split_ifs <;> linarith only [k0,n,hh,sb,sm]
  have t := mul_nonneg (show 0 ≤ b+d-6 by omega) (sub_nonneg.mpr ha)
  by_cases sd : d ≤ 3
  · rw [ite_eq_left (show 1 ≤ d ∧ d ≤ 3 by omega)]
    rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      linarith only [t,hh,ha,hz,n,sm,sb,sd]
  rw [ite_eq_right (show ¬(1 ≤ d ∧ d ≤ 3) by omega)]
  rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    linarith only [t,hh,ha,hz,hd',n,sm,sb,sd]

end A25.EvenCase