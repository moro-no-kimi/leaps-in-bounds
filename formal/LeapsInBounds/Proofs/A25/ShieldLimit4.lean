import LeapsInBounds.Proofs.A25.CornerCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma masks254 (g : Good x) (n : N x 18=254) :
    Slack x=2 ∧ ((N x 20=2 ∧ N x 22=2) ∨ (N x 20=6 ∧ N x 22=0)) := by
  have := twoFarPairs g;have := (flatTotals g).1;have := extraFar g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have := slackTotal g;omega

theorem no254 (g : Good x) (n : N x 18=254) : False := by
  have c := slackCap g;have := scoreNoLast g;have j := (scoreFloor g).1
  have k := activeRange g;have b := budget32 g
  obtain ⟨s,t⟩ := masks254 g n
  rcases t with ⟨u,v⟩|⟨u,v⟩
  · have := shieldLongPrice g s.le (by omega) (by omega);omega
  have p : 7 ≤ parityCount x := by
    by_contra! low
    have f : parityCount x=5 := by omega
    rw [f] at b;norm_num at b
    obtain ⟨a,w,h,l,m,_⟩ := shieldPick g s.le ∅ (by simp;omega)
    have := dearPrice g h l m;have := tiredOrder x (bank x a w);omega
  obtain ⟨i,j,e,d⟩ := hasFive g (by omega)
  obtain ⟨a,w,h,l,m,o,_⟩ := shieldPick g s.le (same x i j) (by rw [same_size,e];omega)
  have r := cornerCross g e.ge (fivePrice g e d) h m l (fun t => o (mem_filter.mpr ⟨mem_univ _,t⟩));omega

theorem cap252 (g : Good x) : N x 18 ≤ 252 := by
  have := cap254 g;have := countEven x 18 (by decide);have : N x 18≠254 := no254 g;omega

end A25.EvenCase