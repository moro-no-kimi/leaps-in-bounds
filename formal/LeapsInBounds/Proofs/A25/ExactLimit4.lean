import LeapsInBounds.Proofs.A25.ExactSites4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

theorem no260 (g : Good x) (n : N x 18=260) : False := by
  obtain ⟨i,j,e,d⟩ := marked20 g n
  obtain ⟨k,l,p,q,z⟩ := other20 g n e
  have il : i≠l := by
    rintro rfl
    have m := matchEq g e.ge;have u := matchEq g (i:=i) (j:=k) (by rw [Dsymm,z]);exact q (u.symm.trans m)
  have h : same x i j ⊆ same x i k := by
    intro a ha
    have t : x i a=x j a := (mem_filter.mp ha).2
    obtain ⟨v,b⟩ := exactSites g n e t
    have y : x k a=x l a := by
      by_contra bad
      exact (exactCross g n z v bad).2 i (by simp [p.symm,il]) (exactPair g n e).2.2.1 d b
    have u := (exactSites g n z y).2
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have r : X x i a=X x k a := by
      unfold pref at b u
      split_ifs at b u <;> first | omega | (rcases Xpm x i a with h1|h1 <;> rcases Xpm x k a with h2|h2 <;> simp_all only [one_mul,neg_one_mul] <;> omega)
    unfold X at r;cases h1 : x i a <;> cases h2 : x k a <;> simp [h1,h2,sg,bit] at r ⊢
  have u := same_meet x i j k;rw [inter_eq_left.mpr h,same_size] at u
  have := g i k p.symm;have := g j k q.symm;omega

theorem cap258 (g : Good x) : N x 18 ≤ 258 := by
  have := cap260 g;have := countEven x 18 (by decide);have v : N x 18≠260 := no260 g;omega

end A25.EvenCase