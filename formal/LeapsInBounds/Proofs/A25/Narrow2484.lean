import LeapsInBounds.Proofs.A25.Frame2484
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma range248 (g : Good x) (s : Slack x=4) (t : N x 20+2*N x 22=8) :
    N x 14+N x 22≤30 ∧ (28 < N x 14+N x 22 → parityCount x=11) ∧
     (parityCount x=7 → N x 14+N x 22≤22 ∧ N x 22≤2) := by
  have := scoreNoLast g;have := fix248 g;have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  rcases active713 g with k|k|k|k
  · have := cashSeven g k;have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
    have := plain g k (T:=16) (by omega);omega
  · have := (cash9 g k).1;omega
  · have := (cash11 g k).1;omega
  have := (cash13 g k).1;omega
lemma long248 (g : Good x) (s : Slack x=4) (t : N x 20+2*N x 22=8) (u : 0<N x 22) :
    parityCount x=7 ∧ S x=24 ∧ N x 20=4 ∧ N x 22=2 ∧ N x 14=20 ∧
      (∑ i, zen x i)=1 ∧ (∑ i, residualD x i)=0 ∧ Loose x=0 := by
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have := glassZero g;have := (cashSides g).2.1;have := looseSum g;have := range248 g s t
  have a := rayTotal g (by omega);unfold tollRay at a
  have v : 0 ≤ ∑ i, rays x i := sum_nonneg fun i _ => sum_nonneg fun j _ => rayNN x i j
  have r := rentSingle g u (by omega) (by omega)
  have := active713 g
  have k : parityCount x=7 := by by_cases m : N x 22=2 <;> split at a <;> omega
  have := cashSeven g k;have := scoreNoLast g;have := fix248 g;have := (parity54 g).2
  have := plain g k (T:=16) (by omega);split at a <;> omega
lemma short248 (g : Good x) (s : Slack x=4) (t : N x 20+2*N x 22=8) (u : N x 22=0) :
    parityCount x=11 ∧ N x 20=8 ∧ N x 14=30 ∧ (∑ i, residualD x i)+Loose x ≤ 1 := by
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := plainZen g;have := circCap g;have := range248 g s t;have := active713 g
  have := looseSum g;have := (cashSides g).2.1;have := (parity54 g).2;have := scoreNoLast g;have := fix248 g
  have := litLow g (by omega);have := blueAlternative g;omega

end A25.EvenCase
