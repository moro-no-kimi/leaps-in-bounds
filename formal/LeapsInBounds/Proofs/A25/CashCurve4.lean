import LeapsInBounds.Proofs.A25.CashShort4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {K L T C M P Q : ℤ}
lemma cashSoloScale (p : CashPlan K L T C M P Q) (b d a h : ℤ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hd' : d ≤ 5) (ha : a ≤ K) (hh : 4*a=2*K+h) (hz : h ≤ 18+12*d-4*b) :
    let w := min b 2
    28*(a*(2*b)+prize K d)+L*w+200*(if d ≤ 3 then d else 0) ≤
      (28*K+76+L)*b+(10*w*h-24*w^2+4*((2*w-1)*b))+T*d := by
  dsimp only
  have dd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  by_cases sb : b < 2
  · rw [min_eq_left (by omega : b ≤ 2)]
    rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;>
      unfold prize <;> split_ifs <;> omega
  rw [min_eq_right (by omega : 2 ≤ b)]
  have h0 := mul_nonneg (show 0 ≤ 14*b-20 by omega) (sub_nonneg.mpr hz)
  have h1 := mul_nonneg (show 0 ≤ 14*b-20 by omega) (show 0 ≤ 2*K-h by omega)
  have h2 := congrArg (fun y : ℤ => b*y) hh
  rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> rcases dd with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [prize] at h0 h1 ⊢
  · linarith only [h0,h2,sb,sq_nonneg (b-2),sq_nonneg (b-3),sq_nonneg (b-4)]
  · linarith only [h0,h2,sb,sq_nonneg (b-2),sq_nonneg (b-3),sq_nonneg (b-4)]
  · by_cases m : b ≤ 6
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-6),sq_nonneg (b-7)]
  · by_cases m : b ≤ 9
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-9),sq_nonneg (b-10)]
  · by_cases m : b ≤ 12
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-12),sq_nonneg (b-13)]
  · by_cases m : b ≤ 15
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-15),sq_nonneg (b-16)]
  · linarith only [h0,h2,sb,sq_nonneg (b-2),sq_nonneg (b-3),sq_nonneg (b-4)]
  · linarith only [h0,h2,sb,sq_nonneg (b-2),sq_nonneg (b-3),sq_nonneg (b-4)]
  · by_cases m : b ≤ 5
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-5),sq_nonneg (b-6)]
  · by_cases m : b ≤ 8
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-8),sq_nonneg (b-9)]
  · by_cases m : b ≤ 11
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-11),sq_nonneg (b-12)]
  · by_cases m : b ≤ 14
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-14),sq_nonneg (b-15)]
  · linarith only [h0,h2,sb,sq_nonneg (b-2),sq_nonneg (b-3),sq_nonneg (b-4)]
  · linarith only [h0,h2,sb,sq_nonneg (b-2),sq_nonneg (b-3),sq_nonneg (b-4)]
  · by_cases m : b ≤ 4
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-4),sq_nonneg (b-5)]
  · by_cases m : b ≤ 7
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-7),sq_nonneg (b-8)]
  · by_cases m : b ≤ 10
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-10),sq_nonneg (b-11)]
  · by_cases m : b ≤ 13
    · linarith only [h1,h2,m]
    linarith only [h0,h2,m,sq_nonneg (b-13),sq_nonneg (b-14)]

end A25.EvenCase