import LeapsInBounds.Proofs.A25.GlassLit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma glassShape7 (g : Good x) (n : N x 18=246) (k : parityCount x=7) :
    S x=24 ∧ N x 14=14 ∧ N x 22=2 ∧ (∑ i, zen x i)=2 ∧ Loose x=0 ∧ (∑ i, residualD x i)=0 := by
  obtain ⟨s,t,pk,v⟩ := glass246 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := smallCrowns g (by omega);have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have := looseSum g;have := plainZen g;have := cashSides g;have := glassZero g
  have := scoreNoLast g;have := (parity54 g).2
  have a := blueAlternative g;have y := litLow g;have l := blueDouble g
  have p := plain g k (T:=16) (by omega)
  have z := cashSeven g k
  have r := looseBounds g (by omega);rw [k] at r
  rcases (show N x 22=0 ∨ N x 22=2 ∨ N x 22=4 by omega) with m|m|m <;> omega
lemma glassShape9 (g : Good x) (n : N x 18=246) (k : parityCount x=9) :
    S x=30 ∧ N x 22≤2 ∧ N x 14+N x 22=22 ∧ (∑ i, residualD x i)=0 ∧ Loose x≤2 ∧ (N x 22=0 → Loose x=0) := by
  obtain ⟨s,t,pk,v⟩ := glass246 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := smallCrowns g (by omega);have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have := looseSum g;have := plainZen g;have := cashSides g;have := glassZero g
  have := scoreNoLast g;have := (parity54 g).2
  have a := blueAlternative g;have y := litLow g;have l := blueDouble g
  have p := plain g k (T:=16) (by omega)
  have z := cash9 g k
  have r := looseBounds g (by omega);rw [k] at r
  rcases (show N x 22=0 ∨ N x 22=2 ∨ N x 22=4 by omega) with m|m|m <;> omega
lemma glassShape11 (g : Good x) (n : N x 18=246) (k : parityCount x=11) :
    S x=32 ∧ 2≤N x 22 ∧ N x 14+N x 22=24 ∧ (∑ i, residualD x i)=0 ∧ (N x 22=2 → Loose x=0) := by
  obtain ⟨s,t,pk,v⟩ := glass246 g n
  have := countEven x 22 (by decide);have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ ∑ i, residualD x i from sum_nonneg fun i _ => residualNN x i)
  have := smallCrowns g (by omega);have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have := looseSum g;have := plainZen g;have := cashSides g;have := glassZero g
  have := scoreNoLast g;have := (parity54 g).2
  have a := blueAlternative g;have y := litLow g;have l := blueDouble g
  have p := plain g k (T:=16) (by omega)
  have z := cash11 g k
  have t0 := glassFresh g
  rcases (show N x 22=0 ∨ N x 22=2 ∨ N x 22=4 by omega) with m|m|m <;> omega

end A25.EvenCase
