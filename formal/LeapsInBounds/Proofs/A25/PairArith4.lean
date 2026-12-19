import LeapsInBounds.Proofs.A25.PairFloor4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma pairSlope (d p : ℤ) (a : d ≤ 5)
    (jp : p=if d=0 then 2 else if d≤3 then 1 else 0) :
    0 ≤ p ∧ p ≤ 2 ∧ d ≤ 5-2*p ∧ d ≤ 6-3*p := by
  split_ifs at jp <;> omega

lemma pairArith (K B R T Y P V q : ℤ)
    (ko : 5 ≤ K ∧ K ≤ 15 ∧ K%2=1) (n : q=16 ∨ q=18 ∨ q=20)
    (b : 2*(3*q+B-32)+(K-11)^2 ≤ 64) (a : 0 ≤ B)
    (p : 0 ≤ P) (u : V ≤ q-10-2*P) (z : V ≤ q-8-3*P)
    (m : 0 ≤ R ∧ R ≤ V ∧ 2*T ≤ 8+V+R ∧
      (V-R≤3 → Y≤V) ∧ (V-R≤4 → 4*(Y-R)≤7*(V-R)) ∧
      4*(Y-R)≤K*(V-R) ∧ (9≤K → 5*(Y-R)≤K*(V-R)))
    (s : (B+R<10 → 4*K ≤ Y+5*P) ∧ (B+R<20 → 2*K ≤ Y+5*P) ∧
      (B+R<30 → B+2*T<36 → K ≤ Y+5*P))
    (w : B+R<30 → B+2*T<38 → K ≤ Y+5*P+3) : False := by
  obtain ⟨r1,r2,t,f,j,h,c⟩ := m
  have k : K=5 ∨ K=7 ∨ K=9 ∨ K=11 ∨ K=13 ∨ K=15 := by clear n s w f j c;omega
  clear ko
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at b h c s w
  all_goals omega

end A25.EvenCase
