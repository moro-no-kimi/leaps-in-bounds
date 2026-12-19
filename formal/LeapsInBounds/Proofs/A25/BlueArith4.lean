import LeapsInBounds.Proofs.A25.BlueSite4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma blueAlternative (g : Good x) :
    30 ≤ N x 14+(∑ i, residualD x i) ∨
    52+4*(∑ i, zen x i)+2*Loose x ≤ N x 14+2*Slack x+2*circ x+2*N x 22 ∨
    2*parityCount x ≤ 2*(Lit x+5*(∑ i, zen x i))+3*N x 22 := by
  by_cases l : ∀ a u, (u=1 ∨ u= -1) → (bank x a u).card=28 → ¬lightBank x a u
  · exact .inr (.inr (litSingle g l))
  push Not at l;obtain ⟨a,u,h,b,y⟩ := l;have := blueLight g h b y;omega
lemma blueDouble (g : Good x) (h : N x 14+(∑ i, residualD x i)<20) :
    4*parityCount x ≤ 2*(Lit x+5*(∑ i, zen x i))+6*N x 22 := by
  have := litMulti g (.inr (.inl ⟨rfl,h⟩) : darkNeed x 2);omega
lemma cash9 (g : Good x) (k : parityCount x=9) :
    S x ≤ 30 ∧ 14328+894*N x 20+962*N x 22+52*circ x+92*(∑ i, zen x i)+400*(∑ i, freshCost x i) ≤
      716*N x 14+850*Slack x := by
  have p : CashPlan (parityCount x) 30 850 894 962 52 46 := by unfold CashPlan;omega
  have l : S x ≤ 30 := by have h := budget32 g;rw [k] at h;norm_num at h;omega
  have t := cashLower g p l;rw [k] at t;norm_num at t;exact ⟨l,by omega⟩
lemma cash11 (g : Good x) (k : parityCount x=11) :
    S x ≤ 32 ∧ 17512+1004*N x 20+1244*N x 22+224*circ x+312*(∑ i, zen x i)+400*(∑ i, freshCost x i) ≤
      832*N x 14+964*Slack x := by
  have p : CashPlan (parityCount x) 32 964 1004 1244 224 156 := by unfold CashPlan;omega
  have l : S x ≤ 32 := by have h := budget32 g;rw [k] at h;norm_num at h;omega
  have t := cashLower g p l;rw [k] at t;norm_num at t;exact ⟨l,by omega⟩
lemma cash13 (g : Good x) (k : parityCount x=13) :
    S x ≤ 30 ∧ 20696+1194*N x 20+1522*N x 22+0*circ x+0*(∑ i, zen x i)+400*(∑ i, freshCost x i) ≤
      940*N x 14+1150*Slack x := by
  have p : CashPlan (parityCount x) 30 1150 1194 1522 0 0 := by unfold CashPlan;omega
  have l : S x ≤ 30 := by have h := budget32 g;rw [k] at h;norm_num at h;omega
  have t := cashLower g p l;rw [k] at t;norm_num at t;exact ⟨l,by omega⟩
lemma cashSeven (g : Good x) (k : parityCount x=7) :
    S x ≤ 24 ∧ 448+30*N x 20+36*N x 22 ≤ 28*N x 14+32*Slack x ∧
    448+6*N x 20+36*N x 22 ≤ 28*N x 14+19*Slack x := by
  have h := budget32 g;rw [k] at h;norm_num at h
  exact ⟨by omega,cash7 g k (by omega),cash7 g k (by omega)⟩
lemma blue240 (g : Good x) (n : N x 18=240) :
    parityCount x=11 ∧ Slack x=10 ∧ N x 20+2*N x 22=10 ∧ N x 22≤4 ∧
    N x 14+N x 22=22 ∧ circ x=0 ∧ 34*N x 22+156*(∑ i, zen x i) ≤ 196 := by
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have := extraFar g;have := twoFarPairs g;have := (parity54 g).2;have := circEven g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  obtain ⟨f,z,_,_⟩ := cashSides g
  rcases active713 g with k|k|k|k
  · have := cashSeven g k;omega
  · have := cash9 g k;have o : N x 22≤4 := by omega
    rcases (show N x 22=0 ∨ N x 22=2 ∨ N x 22=4 by omega) with m|m|m <;> omega
  · have := cash11 g k
    have a : N x 20+2*N x 22=10 := by omega
    have v : S x=32 := by omega
    rcases (show N x 22=0 ∨ N x 22=2 ∨ N x 22=4 by omega) with m|m|m <;> omega
  have := cash13 g k;omega

end A25.EvenCase