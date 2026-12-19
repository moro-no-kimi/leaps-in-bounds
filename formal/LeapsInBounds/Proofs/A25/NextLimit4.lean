import LeapsInBounds.Proofs.A25.NextMask4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma fourShort (g : Good x) (d : 4 ≤ deg x 18 i) (w : I) : D x i w < 20 := by
  by_cases ne : i=w
  · rw [ne,Dself];decide
  have y := middlePrice g i;unfold deficit at y
  have := deg_nn x 20 i;have := deg_nn x 22 i
  have := noLast g i w;have := lengths g i w ne;have z := degHere x i w
  by_cases a : D x i w=20
  · rw [a] at z;omega
  by_cases b : D x i w=22
  · rw [b] at z;omega
  omega

lemma fourTariff (g : Good x) (d : 4 ≤ deg x 18 i) (a : J) :
    pref x i a*tariff x i a ≤ 2*deg x 14 i+8*deficit x i := by
  have b : shade x i a ≤ deficit x i := by
    have := defPos4 g i;unfold shade;rw [ite_eq_left (by omega)]
    by_cases z : blind x i a=1
    · have := blindCap g z;unfold deficit;omega
    have t : blind x i a=0 := by unfold blind at *;split_ifs at * <;> omega
    omega
  rw [tariffSolo (fourShort g d),soloFare]
  have := defPos4 g i;have := deg_nn x 14 i;unfold pref;split <;> omega

lemma anyActive (g : Good x) : ∃ a, ev x a=1 := by
  by_contra! h
  have y := (activeRange g).1;unfold parityCount at y
  rw [sum_eq_zero (fun a _ => (classVal x a).resolve_right (h a))] at y;omega

lemma nextPairTariff (g : Good x) (e : D x i j=20) (a : J)
    (l : 2 ≤ deg x 18 i+deg x 18 j) (d : deg x 18 i+deg x 18 j≤3) (b : deg x 14 i+deg x 14 j ≤ 3) :
    pref x i a*tariff x i a+pref x j a*tariff x j a ≤ 8 := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have aux {v w : I} (t : D x v w=20) (r : deg x 18 v+deg x 18 w+deg x 14 v+deg x 14 w ≤ 6) :
      pref x v a*tariff x v a ≤ if deg x 18 v=0 then 8 else 0 := by
    rw [tariffFar g t.ge]; unfold pref fare;split_ifs <;> omega
  have := aux e (by omega);have := aux f (by omega);split_ifs at * <;> omega

theorem no262 (g : Good x) (n : N x 18=262) : False := by
  obtain ⟨_,_,s,_,i,j,e⟩ := nextStart g n
  obtain ⟨k,d⟩ := nextFive g n e
  have b := budget32 g;rw [k] at b;norm_num at b
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have t := (nextTotal g n e).2.1
  have q := midErase e
  have r := sum_nonneg (s:=({i,j} : Finset I)ᶜ) (fun z _ => sum_nonneg (s:=({i,j} : Finset I)ᶜ) (fun v _ => eNonneg x 14 z v))
  obtain ⟨a,ha⟩ := anyActive g
  have y := nextPairTariff g e a (nextTotal g n e).1.1 d (by omega)
  have h (v : I) (hv : v ∈ ({i,j} : Finset I)ᶜ) : pref x v a*tariff x v a ≤ 2*deg x 14 v+8*deficit x v := by
    have z := single_le_sum (f:=deficit x) (fun r _ => defPos4 g r) hv
    rw [t] at z;exact fourTariff g (by unfold deficit at z;omega) a
  have z := sum_le_sum h;rw [sum_add_distrib,← mul_sum,← mul_sum,t] at z
  have u := sum_le_sum_of_subset_of_nonneg (f:=deg x 14) (subset_univ ({i,j} : Finset I)ᶜ) (fun v _ _ => deg_nn _ _ _)
  change (∑ v ∈ ({i,j} : Finset I)ᶜ, deg x 14 v) ≤ N x 14 at u
  have p := tariffSite g a
  rw [ha,← sum_add_sum_compl ({i,j} : Finset I),sum_pair ne] at p;omega

theorem cap260 (g : Good x) : N x 18 ≤ 260 := by
  have := cap262 g;have := countEven x 18 (by decide);have w : N x 18 ≠ 262 := no262 g;omega

end A25.EvenCase