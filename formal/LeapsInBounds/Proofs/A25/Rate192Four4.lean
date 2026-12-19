import LeapsInBounds.Proofs.A25.Price22Four4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

theorem middle192 (g : Good x) (s : S x=28 ∨ S x=30) :
    (S x=28 → 192 ≤ N x 18) ∧ (S x=30 → 192 ≤ N x 18) := by
  obtain ⟨k,a,m⟩ := topCuspGrid g (by omega)
  have l := nearTrace g (by have := sq_nonneg (parityCount x-11);omega) 16 (by omega) (by omega)
  have e := scoreEq g;norm_num at e
  have := cubicIdentity g;have := newCusp g (by omega)
  have nn22 : 0 ≤ N x 22 := sum_nonneg fun v _ => deg_nn x 22 v
  have := pay22 g (by omega)
  have nn : 1729+8*S x ≤ spreadSum x-20*A x+1944 := by
    have r := (noNegativeTotal g).2.2.2.2
    have z (i : I) : (H x i-2)*(H x i-18)=H x i^2-20*H x i+36 := by ring
    simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
    unfold spreadSum;omega
  have z : A x=36 → 1872 ≤ spreadSum x+B x := by
    intro t;have r := highSpread g (by omega);rw [t] at r;omega
  have q9 : S x=30 → A x=36 → 636 ≤ cyc (gap x) (gap x) (gap x) := fun u v => (ninePressure g u v).1
  have := wasteSix g (by omega);have := countEven x 18 (by decide)
  rcases k with k|k|k <;> rcases s with s|s <;> rw [k,s] at m <;> norm_num at m <;>
    rw [k,m] at l <;> norm_num at l <;> omega

theorem rate192 (g : Good x) : 192 ≤ N x 18 := by
  have s := scoreFloor g;have := (parity54 g).2;have := straightRate g
  rcases (show S x ≤ 26 ∨ (S x=28 ∨ S x=30) ∨ S x=32 by omega) with y|y|y
  · omega
  · have := middle192 g y;omega
  obtain ⟨a,b⟩ := s.2 y
  have nn22 : 0 ≤ N x 22 := sum_nonneg fun v _ => deg_nn x 22 v
  have := pay22 g (by omega);have := spinTrace g a b;have := cubicIdentity g;have := newCusp g (by omega);have := countEven x 18 (by decide);omega


end A25.EvenCase
