import LeapsInBounds.Proofs.A25.CashTotal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {K L T C M P Q : ℤ}
theorem cashLower (g : Good x) (p : CashPlan (parityCount x) L T C M P Q) (l : S x ≤ L) :
    1592*parityCount x+C*N x 20+M*N x 22+P*circ x+
      2*Q*(∑ i, zen x i)+400*(∑ i, freshCost x i) ≤
      2*(28*parityCount x+76+L)*N x 14+T*Slack x := by
  have a := fundsBounds g
  have b : 0 ≤ N x 22 := sum_nonneg fun i _ => deg_nn x 22 i
  have c : 0 ≤ N x 20 := sum_nonneg fun i _ => deg_nn x 20 i
  have h := fundsFloor (funds x) L 0 (by omega) (by omega)
  linarith only [cashPressure g p,h]
lemma doubleZen (g : Good x) (k : 9 ≤ parityCount x) (s : Slack x=4) (a : N x 20=4) (b : N x 22=4)
    (c : N x 14 ≤ 28) : 1 ≤ ∑ i, zen x i := by
  have := (slackCap g).1
  have h := rentSingle g (by omega) (by omega) (by omega)
  have t := rayTotal g (by omega)
  have := sum_nonneg (s:=univ) fun v _ => sum_nonneg (s:=univ) fun a _ => rayNN x v a
  change 0 ≤ ∑ v, rays x v at this
  unfold tollRay at t;split at t <;> omega
lemma no238k9 (g : Good x) (k : parityCount x=9) (n : N x 18=238) : False := by
  have p : CashPlan (parityCount x) 30 850 894 962 52 46 := by unfold CashPlan;omega
  have l : S x ≤ 30 := by have h := budget32 g;rw [k] at h;norm_num at h;omega
  have t := cashLower g p l;rw [k] at t;norm_num at t
  obtain ⟨f,z,w,h⟩ := cashSides g
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have a : Slack x=4 ∧ N x 20=4 ∧ N x 22=4 ∧ N x 14 ≤ 28 := by
    by_cases y : N x 20=0
    · have s : Slack x ≤ 6 := by omega
      have := h s;omega
    by_cases j : N x 20=2 <;> by_cases v : Slack x=4 <;> omega
  have y := doubleZen g (by omega) a.1 a.2.1 a.2.2.1 a.2.2.2
  have q := cashPressure g p;rw [k] at q;norm_num at q
  have j := fundsBounds g
  have r := fundsFloor (funds x) 30 2 (by omega) (by omega)
  have r' : 112 ≤ 2*funds x*(30-funds x) := by linarith only [r]
  omega
lemma no238k11 (g : Good x) (k : parityCount x=11) (n : N x 18=238) : False := by
  have p : CashPlan (parityCount x) 32 964 1004 1244 224 156 := by unfold CashPlan;omega
  have l : S x ≤ 32 := by have h := budget32 g;rw [k] at h;norm_num at h;omega
  have t := cashLower g p l;rw [k] at t;norm_num at t
  obtain ⟨f,z,w,h⟩ := cashSides g
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  have a : Slack x=4 ∧ N x 20=4 ∧ N x 22=4 ∧ N x 14 ≤ 28 := by
    by_cases y : N x 20=0
    · have s : Slack x ≤ 6 := by omega
      have := h s;omega
    by_cases j : N x 20=2 <;> by_cases v : Slack x=4 <;> omega
  have y := doubleZen g (by omega) a.1 a.2.1 a.2.2.1 a.2.2.2
  omega
lemma no238k13 (g : Good x) (k : parityCount x=13) (n : N x 18=238) : False := by
  have p : CashPlan (parityCount x) 30 1150 1194 1522 0 0 := by unfold CashPlan;omega
  have l : S x ≤ 30 := by have h := budget32 g;rw [k] at h;norm_num at h;omega
  have t := cashLower g p l;rw [k] at t;norm_num at t
  obtain ⟨f,z,w,h⟩ := cashSides g
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackPositive g
  have c : 0 ≤ circ x := sum_nonneg fun i _ => by have := crown01 x i;omega
  omega
theorem no238 (g : Good x) (n : N x 18=238) : False := by
  rcases active713 g with k|k|k|k
  · exact no238Seven g k n
  · exact no238k9 g k n
  · exact no238k11 g k n
  exact no238k13 g k n
theorem rate240 (g : Good x) : 240 ≤ N x 18 := by
  by_contra u;apply no238 g;have := countEven x 18 (by decide);have := rate238 g;omega

end A25.EvenCase