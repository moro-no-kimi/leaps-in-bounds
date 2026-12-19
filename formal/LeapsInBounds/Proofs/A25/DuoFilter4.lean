import LeapsInBounds.Proofs.A25.DuoLocal4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma duoFilter (K B R T Y p r d e q : ℤ)
    (ko : 5 ≤ K ∧ K ≤ 15 ∧ K%2=1) (n : q=12 ∨ q=14)
    (b : 2*(3*q+B-32)+(K-11)^2 ≤ 64) (a : d ≤ 5) (c : e ≤ 5)
    (jp : p=if d=0 then 2 else if d≤3 then 1 else 0)
    (jr : r=if e=0 then 2 else if e≤3 then 1 else 0)
    (m : 0 ≤ R ∧ R ≤ q-20+d+e ∧ 2*T ≤ 8+(q-20+d+e)+R ∧
      (q-20+d+e-R≤3 → Y≤q-20+d+e) ∧ (q-20+d+e-R≤4 → 4*(Y-R)≤7*(q-20+d+e-R)))
    (s : (B+R<10 → 4*K ≤ Y+5*p+5*r) ∧ (B+R<20 → 2*K ≤ Y+5*p+5*r) ∧
      (B+R<30 → B+4*T<52 → K ≤ Y+5*p+5*r))
    (u : B+R<30 → B+4*T<56 → K ≤ Y+5*p+5*r+3)
    (z : d=5 → B+R<34 → B+4*T<56 → K ≤ Y+5*p+5*r+5) :
    q=14 ∧ K=9 ∧ B=20 ∧ R=0 ∧ d=3 ∧ e=3 ∧ Y≤0 := by
  have sub : B+3*q ≤ 64 := by
    clear m s u z jp jr n ko;have := sq_nonneg (K-11);omega
  have low : (K≤7 → B+3*q ≤ 56) ∧ (K=5 → B+3*q ≤ 46) ∧ (K=9 → B+3*q ≤ 62) := by
    clear m s u z jp jr n
    rcases (show K=5 ∨ K=7 ∨ K=9 ∨ 11≤K by omega) with h|h|h|h
    all_goals first | (rw [h] at b;norm_num at b;omega) | omega
  clear b
  obtain ⟨r1,r2,t,v,w⟩ := m
  have p0 : (p=1 ∧ d≤3) ∨ (p=0 ∧ 4≤d) := by
    clear s u z v w low ko jr;split_ifs at jp <;> omega
  have r0 : (r=1 ∧ e≤3) ∨ (r=0 ∧ 4≤e) := by
    clear s u z v w low ko jp p0;split_ifs at jr <;> omega
  clear jp jr
  have t0 : B+4*T<56 := by clear s u z v w low ko p0 r0;omega
  have yp := w (by clear s u z v w low ko p0 r0;omega)
  clear w
  have k0 : B+R<30 := by
    clear s u
    by_contra! bad
    have h : d=5 ∧ e=5 := by clear p0 r0 v low z ko;omega
    have := z h.1 (by clear p0 r0 v low z ko;omega) t0;clear z;omega
  clear z
  have t1 : B+4*T<52 := by
    have := u k0 t0;clear u s
    by_contra! bad
    have h : d=5 ∧ e=5 := by clear p0 r0 v low ko;omega
    omega
  have o := s.2.2 k0 t1
  have s1 := s.1;have s2 := s.2.1
  clear s u t0 k0 t1 t
  rcases p0 with ⟨p0,d0⟩|⟨p0,d0⟩ <;> rcases r0 with ⟨r0,e0⟩|⟨r0,e0⟩ <;> omega

end A25.EvenCase