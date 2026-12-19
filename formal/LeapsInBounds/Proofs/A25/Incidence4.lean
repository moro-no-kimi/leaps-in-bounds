import LeapsInBounds.Proofs.A25.Cases4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u : Fin m}

def excess (x : Code m) (i u v : Fin m) := 6*(D x i v-12)+(D x u v-12)+
    ∑ b ∈ shell x i 18, (D x b v-12)
lemma excessRibbon (x : Code m) (p : deg x 18 i = 5) (u v : Fin m) :
    ip (X x v) (ribbon x i u) = 12-2*excess x i u v := by
  have z (b : Fin m) : dot x v b = 1-2*(D x b v-12) := by rw [dot_dist,Dsymm]; ring
  rw [ipRibbon,ipShell,ipLine,ipLine,Dsymm x v i,Dsymm x v u]
  simp only [z,sum_sub_distrib,sum_const,nsmul_eq_mul,shell_card,p,← mul_sum,excess]; ring

/-- One pair of possible weighted incidence totals for every other row, using the same tips. -/
theorem triangleIncidence (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (r : deg x 18 k = 5)
    (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16) :
    ∃ u v w, D x i u = 18 ∧ D x j v = 18 ∧ D x k w = 18 ∧ ∀ t,
      excess x i u t + excess x j v t + excess x k w t = 12 ∨
      excess x i u t + excess x j v t + excess x k w t = 24 := by
  obtain ⟨_,a,u,v,w,_,_,du,dv,dw,eq⟩ := triangleProjection g p q r e f h
  refine ⟨u,v,w,du,dv,dw,?_⟩; intro t
  have z := eq (X x t)
  have y : ip (X x t) (tri x i j k u v w) = ip (X x t) (ribbon x i u) + ip (X x t) (ribbon x j v) +
      ip (X x t) (ribbon x k w) := by simp only [ip,tri,mul_add,sum_add_distrib]
  rw [y,excessRibbon x p,excessRibbon x q,excessRibbon x r] at z
  rcases Xpm x i a with l|l <;> rcases Xpm x t a with b|b <;> rw [l,b] at z <;> omega
end A25.EvenCase
