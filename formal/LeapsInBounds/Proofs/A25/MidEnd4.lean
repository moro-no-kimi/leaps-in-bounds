import LeapsInBounds.Proofs.A25.MidMark4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midBigTip (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4)
    (t : deg x 18 i ≤ 2) : H x i=22 ∧ deg x 18 i=2 := by
  have y := midUnmarked g n e d
  have z : H x i=22 := by
    apply midAllHigh g (midFourK g n e d);intro a ha
    obtain ⟨u,hu,m,p⟩ := midActive g a ha
    apply (p i).mp;by_contra hi
    have l := midFourLight g n e d a u hu
    let P (v : I) := 10*(E x 18 i v+E x 14 i v)
    have pos (v : I) : 0 ≤ P v := mul_nonneg (by decide) (add_nonneg (eNonneg _ _ _ _) (eNonneg _ _ _ _))
    have h (C : Finset I) (hc : groupSix x a u C) : 10 ≤ ∑ v ∈ C, P v := by
      obtain ⟨c,w,r⟩ := hc
      have f := uniformLine g hu r l c i
      rw [ite_eq_right (show i∉C from fun x => hi (r.sub x)),ite_eq_right hi] at f
      have k := tokenSum g C i f
      unfold P;rw [← mul_sum];omega
    have b := (midFourPrice g n e d hu m P pos h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => pos v)
    unfold P at b;rw [← mul_sum,sum_add_distrib] at b;unfold deg at t y;linarith! only [t,y,b]
  have r := (isoInfo g e.ge).1 e;norm_num at r;have := (biasedFar g (i:=j) (j:=i) (by rw [Dsymm,e])).1
  exact ⟨z,by omega⟩
theorem noFour264 (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=4) : False := by
  have y := midBigTip g n e d
  have z := midBigTip g n (show D x j i=20 by rw [Dsymm,e]) (by omega)
  have := flatSum g i j
  by_cases l : deg x 18 i ≤ 2
  · have := y l;have := z (by omega);omega
  have := z (by omega);omega

end A25.EvenCase
