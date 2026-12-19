import LeapsInBounds.Proofs.A25.EdgeSolo4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {K L R Z : ℤ}
lemma floorFar (g : Good x) (i j : I) : -4*(25-D x i j) ≤ H x i+H x j := by
  have e (a : J) (_ : a ∈ univ) : (if x i a=x j a then (-4:ℤ) else 0) ≤ X x i a*s x a+X x j a*s x a := by
    rcases flatCol g a with h|h|h <;> rw [h] <;> unfold X <;> cases x i a <;> cases x j a <;> decide
  have h := sum_le_sum e;rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  change ((same x i j).card:ℤ)*(-4) ≤ H x i+H x j at h;rw [same_size] at h;linarith only [h]
lemma paidSmall20 (g : Good x) (e : D x i j=20) (h : deg x 18 i+deg x 18 j=3)
    (y : deg x 14 i+deg x 14 j ≤ 3) : fares x i+fares x j ≤ 20+H x i+H x j := by
  have t := fareTilt g e.ge _ rfl;have z := fareTilt g (i:=j) (j:=i) (by rw [Dsymm,e]) _ rfl
  have sy : activeSame x j i=activeSame x i j := by unfold activeSame;simp [same,eq_comm]
  rw [sy] at z
  have := deg_nn x 18 i;have := deg_nn x 18 j;have := activeSameBound x i j;have := floorFar g i j
  have n : deg x 18 i≠0 → fare x i j=0 := by intro q;unfold fare;rw [ite_eq_right q];omega
  have m : deg x 18 j≠0 → fare x j i=0 := by intro q;unfold fare;rw [ite_eq_right q];omega
  by_cases a : deg x 18 i=0
  · rw [m (by omega)] at z;rw [show fare x i j=8 by unfold fare;rw [ite_eq_left a];omega] at t;omega
  rw [n a] at t
  by_cases b : deg x 18 j=0
  · rw [show fare x j i=8 by unfold fare;rw [ite_eq_left b];omega] at z;omega
  rw [m b] at z;omega

def tollPair (s : ℤ) : ℤ := if s<4 then 1 else 2
lemma scale20 (p : TariffPlan K L R Z) (d e b h f : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hb : 0 ≤ b) (ht : d+e ≤ 5) (l : d+e=5 → 5 ≤ b ∧ 40-4*b ≤ h)
    (r : 4 ≤ d+e → 0 < d ∧ 0 < e) (y : d+e=4 → 12-4*b ≤ h)
    (lo : -20 ≤ h) (y0 : d+e=3 → b ≤ 3 → f ≤ 20+h)
    (u : f ≤ 5*(max (if d=0 then 8 else 0) (d+e+b-6)+max (if e=0 then 8 else 0) (d+e+b-6))) :
    let s := 14-3*(d+e)+b
    let w := tollPair s
    28*f+R*(10-(d+e))+L*(w+w) ≤ (28*K+76+L)*s+(10*w*h-16*w^2+4*((2*w-1)*b)) := by
  dsimp only [tollPair]
  by_cases v : 4 ≤ d+e
  · rw [ite_eq_right (show d≠0 by omega),ite_eq_right (show e≠0 by omega)] at u
    rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> split <;> omega
  rw [ite_eq_right (show ¬14-3*(d+e)+b<4 by omega)]
  have a : d+e = 0 → f ≤ 10 * max 8 (d+e+b-6) := by intro q;split_ifs at u <;> omega
  have t : 1 ≤ d+e → f ≤ 5*(max 8 (d+e+b-6)+max 0 (d+e+b-6)) := by intro q;split_ifs at u <;> omega
  clear u
  rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega

end A25.EvenCase