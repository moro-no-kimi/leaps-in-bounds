import LeapsInBounds.Proofs.A25.FarePack4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

noncomputable def fares (x : Code 54) (i : I) := ∑ a, pref x i a*tariff x i a
lemma fareBound (g : Good x) (e : 20 ≤ D x i j) : fares x i ≤ activeSame x i j*fare x i j := by
  have v : 0 ≤ fare x i j := by unfold fare;split <;> omega
  have y (a : J) (_ : a ∈ univ) : pref x i a*tariff x i a ≤ if a ∈ same x i j then ev x a*fare x i j else 0 := by
    rw [tariffFar g e];split
    · exact mul_le_mul_of_nonneg_right (prefEq g i a).2 v
    simp
  have h := sum_le_sum y
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul] at h;exact h
lemma sumFares (g : Good x) (e : 20 ≤ D x i j) :
    fares x i+fares x j ≤ activeSame x i j*(fare x i j+fare x j i) := by
  have h := fareBound g (show 20 ≤ D x j i by rw [Dsymm];exact e)
  have y : same x j i=same x i j := by ext a;simp [same,eq_comm]
  unfold activeSame at h;rw [y] at h;rw [mul_add];exact add_le_add (fareBound g e) h

def fareChecks (c w q : ℤ) := 15*c ≤ 80*w+8*q ∧ 5*c ≤ 30*w+q ∧ 3*c ≤ 22*w
lemma fare20 (d e b c : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : d+e ≤ 5)
    (l : d+e=5 → 5 ≤ b) (r : 4 ≤ d+e → 0 < d ∧ 0 < e)
    (h : c ≤ 5*(max (if d=0 then 8 else 0) (d+e+b-6)+max (if e=0 then 8 else 0) (d+e+b-6))) :
    fareChecks c (3*(14-3*(d+e)+b)-(10-d-e)) (10-d-e) := by
  unfold fareChecks;split_ifs at h <;> omega
lemma fare22 (b c : ℤ) (hb : 5 ≤ b) (h : c ≤ 3*(max 8 (b-6)+max 8 (b-6)))
    (k : b=5 → c ≤ 32) : fareChecks c (3*b-10) 10 := by unfold fareChecks;omega

end A25.EvenCase
