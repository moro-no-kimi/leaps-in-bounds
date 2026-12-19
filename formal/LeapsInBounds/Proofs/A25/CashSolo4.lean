import LeapsInBounds.Proofs.A25.RentDark4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma cashTwin (g : Good x) (e : 20 ≤ D x i j) : cashes x i=fares x i := by
  simp only [cashes,fares,cashFar g e]
def prize (K d : ℤ) : ℤ := if d=0 then 0 else if d≤3 then 8 else if d=4 then 56 else 8*K
lemma cashBonus (g : Good x) (z : ∀ v, D x i v<20) :
    cashes x i ≤ seats x i*(2*deg x 14 i)+prize (parityCount x) (deficit x i) := by
  have t := cap18 g i;have n := deg_nn x 18 i
  by_cases e : deg x 18 i=4 ∧ 3 ≤ deg x 16 i
  · have p (a : J) (_ : a ∈ univ) : pref x i a*cash x i a ≤ pref x i a*(2*deg x 14 i)+2*opposite4 x i a := by
      have b : blind x i a=0 := by
        by_contra y;have h : blind x i a=1 := by unfold blind at y ⊢;split_ifs at y ⊢ <;> omega
        have := blindFour g e.1 h;omega
      rw [cashSolo z,mint,windfall,ite_eq_left e,b];unfold pref opposite4;split_ifs <;> omega
    have h := sum_le_sum p;rw [sum_add_distrib,← sum_mul,← mul_sum] at h
    have := oppositeCount g e.1;unfold cashes seats prize deficit;split_ifs <;> omega
  have h : cashes x i=seats x i*(2*deg x 14 i)+8*(∑ a, pref x i a*blind x i a) := by
    simp only [cashes,cashSolo z,mint,windfall,ite_eq_right e,add_zero,mul_add,mul_left_comm (pref x i _) 8,sum_add_distrib,← sum_mul,← mul_sum,seats]
  have l : (∑ a, pref x i a*blind x i a) ≤ ∑ a, blind x i a := sum_le_sum fun a _ => by unfold pref blind;split_ifs <;> decide
  have w : (∑ a, pref x i a*blind x i a) ≤ seats x i := sum_le_sum fun a _ => by unfold pref blind;split_ifs <;> decide
  have := (seatsBound g i).1
  have := blindCount g (i:=i);have := blindOne g (i:=i);have := blindLeaf g (i:=i)
  unfold prize;unfold deficit at *;split_ifs <;> omega

end A25.EvenCase