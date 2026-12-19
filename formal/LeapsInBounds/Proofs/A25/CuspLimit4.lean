import LeapsInBounds.Proofs.A25.CuspTotal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma topCuspGrid (g : Good x) (s : 28 ≤ S x) :
    (parityCount x=9 ∨ parityCount x=11 ∨ parityCount x=13) ∧ A x=4*parityCount x ∧
    missing x=256-8*S x-4*(parityCount x-11)^2 := by
  obtain ⟨a,b,c⟩ := parityGrid g
  have e := scoreEq g;norm_num at e
  have l : missing x+3*(A x-4*parityCount x)+4*(parityCount x-11)^2=256-8*S x := by
    unfold missing;linarith only [e]
  have := sq_nonneg (parityCount x-11)
  have k : 9 ≤ parityCount x ∧ parityCount x ≤ 13 := by
    constructor <;> by_contra! t
    · nlinarith only [a,c,l,t,s,sq_nonneg (8-parityCount x)]
    nlinarith only [a,c,l,t,s,sq_nonneg (parityCount x-14)]
  have r := (parity54 g).1;omega
lemma pay22 (g : Good x) (s : 28 ≤ S x) : N x 22 ≤ 3*S x-(270-N x 18) := by
  have row (v : I) : 2*deg x 22 v ≤ jointWaste x v := by
    by_cases a : deg x 22 v=0
    · rw [a];simpa using (jointNN g s v).1
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (shell x v 22).card by have := shell_card x v 22;omega)
    have e : D x v w=22 := (mem_filter.mp hw).2
    have u : 20 ≤ D x v w := by omega
    have b := isoInfo g u;have c := isoInfo g (i:=w) (j:=v) (by rw [Dsymm];exact u);rw [Dsymm x w v] at c
    have := b.2.1 e;have := c.2.1 e;have := cost22 g e;have := (farIso g u).1
    have := deg_nn x 20 v;have := deg_nn x 24 v
    unfold jointWaste waste deficit;rw [matchEq g u];omega
  have l := sum_le_sum (s:=univ) (fun v _ => row v)
  rw [← mul_sum,wasteSum g] at l;unfold N at *;unfold I at *;omega

theorem cuspMiddle (g : Good x) (s : S x=28 ∨ S x=30) :
    (S x=28 → 188 ≤ N x 18) ∧ (S x=30 → 188 ≤ N x 18) := by
  obtain ⟨k,a,m⟩ := topCuspGrid g (by omega)
  have l := nearTrace g (by have := sq_nonneg (parityCount x-11);omega) 16 (by omega) (by omega)
  have e := scoreEq g;norm_num at e
  have := cubicIdentity g;have := cuspBound g (by omega)
  have := pay22 g (by omega)
  have nn : 1729+8*S x ≤ spreadSum x-20*A x+1944 := by
    have r := (noNegativeTotal g).2.2.2.2
    have z (i : I) : (H x i-2)*(H x i-18)=H x i^2-20*H x i+36 := by ring
    simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum,massH,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
    unfold spreadSum;omega
  have z : A x=36 → 1872 ≤ spreadSum x+B x := by
    intro t;have r := highSpread g (by omega);rw [t] at r;omega
  have := wasteSix g (by omega);have := countEven x 18 (by decide)
  rcases k with k|k|k <;> rcases s with s|s <;> rw [k,s] at m <;> norm_num at m <;>
    rw [k,m] at l <;> norm_num at l <;> omega

theorem rate188 (g : Good x) : 188 ≤ N x 18 := by
  have s := scoreFloor g;have := (parity54 g).2;have := straightRate g
  rcases (show S x ≤ 26 ∨ (S x=28 ∨ S x=30) ∨ S x=32 by omega) with y|y|y
  · omega
  · have := cuspMiddle g y;omega
  obtain ⟨a,b⟩ := s.2 y
  have := pay22 g (by omega);have := spinTrace g a b;have := cubicIdentity g;have := cuspBound g (by omega);have := countEven x 18 (by decide);omega

end A25.EvenCase