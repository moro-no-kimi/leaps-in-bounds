import LeapsInBounds.Proofs.A25.NetPin4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma netLight (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u)
    (z : ∀ i j, D x i j=22 → x i a≠x j a) :
    60+circ x+2*N x 22 ≤ 2*N x 14+4*Slack x ∨ 52 ≤ N x 14+2*Slack x+2*N x 20+2*N x 22 := by
  have h := sum_le_sum (s:=univ) fun i _ => netPair g hu m z i
  rw [sum_add_distrib,sum_add_distrib,pairSum g,← mul_sum,sum_add_distrib,pairSum g,← mul_sum] at h
  unfold netPin at h
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at h
  change 2*((∑ i, pinLine x a u i)-2*(∑ i ∈ bank x a u, matched x i))+circ x+2*N x 22 ≤ 2*N x 14+4*Slack x at h
  have y (j : I) (_ : j ∈ (bank x a u)ᶜ) : (∑ i ∈ bank x a u, credit14 x i j)+3*high14 x j ≤ min (deg x 14 j) 3 := by
    have t : (∑ i ∈ bank x a u, E x 14 i j) ≤ deg x 14 j := by
      rw [sum_congr rfl (fun i _ => Esymm x 14 i j)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _
    by_cases z : 3 < deg x 14 j <;> simp only [credit14,high14,z,ite_true,ite_false,sum_const_zero] <;> omega
  have t := sum_le_sum y;rw [sum_add_distrib,sum_comm,← mul_sum] at t
  rw [← sum_add_sum_compl (bank x a u) (pinLine x a u)] at h
  have eq (v : I) (hv : v ∈ bank x a u) : pinLine x a u v=costPin x a u v+2*matched x v-spare14 x a u v := ite_eq_left hv
  have ne (v : I) (hv : v ∈ (bank x a u)ᶜ) : pinLine x a u v=min (deg x 14 v) 3 := ite_eq_right (mem_compl.mp hv)
  rw [sum_congr rfl eq,sum_congr rfl ne,sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  unfold spare14 at h
  have w := pinPack g hu l m (costPin x a u) (cornerPay x a u) (10-skipped x a u)
    (pinNN x a u) (cornerNN g a u) (by rintro C ⟨c,v,p⟩;exact pinSix g hu m l p c) (fun _ _ => cornerNormal g hu l m)
  have := cornerTotal g a u;unfold skipped at w;omega

theorem zeroShape (g : Good x) (s : Slack x=0) :
    N x 18=240 ∧ N x 20=0 ∧ N x 22=6 ∧ N x 14=S x ∧ (parityCount x=7 ∨ parityCount x=9) := by
  have := slackTotal g;have := circCap g;have := circFit g;have := scoreNoLast g
  have := cap248 g;have := rate238 g
  have := countEven x 18 (by decide);have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have n : N x 18=240 := by omega
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have h : N x 18=240 ∧ ((N x 20=0 ∧ N x 22=6) ∨ (N x 20=4 ∧ N x 22=4)) := by omega
  clear * - h s g
  have := scoreNoLast g;have := circFit g;have b := (scoreFloor g).1;have k := active713 g
  by_cases p : 3*N x 22 < 2*parityCount x
  · obtain ⟨a,u,t,l,m,_,z⟩ := shieldPick g (by omega) ∅ (by simp;omega)
    have := netLight g t m l z
    obtain ⟨i,j,e⟩ := hasD x 22 (by omega)
    have v := splitCross g (show 20 ≤ D x i j by omega) t m l (z i j e)
    have := fiveMarks g e;have := (slackCap g).1;omega
  omega

end A25.EvenCase