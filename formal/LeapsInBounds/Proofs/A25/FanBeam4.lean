import LeapsInBounds.Proofs.A25.FanSite4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def beam (x : Code 54) (i j : I) (a b : J) :=
  ∑ k ∈ arms x i j, ∑ v ∈ arms x k i, X x v a * X x v b
lemma beamLine (x : Code 54) (i j : I) (a : J) (f : J → ℤ) :
    ip f (beam x i j a) = ∑ k ∈ arms x i j, ∑ v ∈ arms x k i, X x v a * ip f (X x v) := by
  simp only [beam,ip,mul_sum];rw [sum_comm];apply sum_congr rfl;intro k _;rw [sum_comm];apply sum_congr rfl
  intro v _;apply sum_congr rfl;intro t _;ring
lemma beamZero {a : J} (b : ∀ k ∈ arms x i j, vec x (arms x k i) a=0) (f : J → ℤ)
    (h : ∀ k ∈ arms x i j, ∃ c, ∀ v ∈ arms x k i, ip f (X x v)=c) : ip f (beam x i j a)=0 := by
  rw [beamLine];apply sum_eq_zero;intro k hk;obtain ⟨c,t⟩ := h k hk
  have z : ∑ v ∈ arms x k i, X x v a=0 := b k hk
  rw [sum_congr rfl (fun v hv => congrArg (fun l => X x v a*l) (t v hv)),← sum_mul,z,zero_mul]
lemma beamSite (x : Code 54) (p : fan x i) (e : D x i j=18) (a : J) : beam x i j a a=16 := by
  have h (k : I) (hk : k ∈ arms x i j) : ∑ v ∈ arms x k i, X x v a*X x v a=4 := by
    simp only [← sq,Xsq,sum_const,nsmul_eq_mul,sideSize x p (memArms.mp hk).2,mul_one]
  unfold beam;rw [sum_congr rfl h,sum_const,nsmul_eq_mul,armSize e p.2.1];decide
lemma beamTip (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s)
    {a : J} (b : ∀ k ∈ arms x i j, vec x (arms x k i) a=0)
    (hk : k ∈ arms x i j) {v : I} (hv : v ∈ arms x k i) : ip (X x v) (beam x i j a)=24*X x v a := by
  have z (l : I) (hl : l ∈ arms x i j) : (∑ w ∈ arms x l i, X x w a * ip (X x v) (X x w))=
      if l=k then 24*X x v a else 0 := by
    have t : ∑ w ∈ arms x l i, X x w a=0 := b l hl
    by_cases n : l=k
    · subst l
      have h (w : I) (hw : w ∈ arms x k i) : X x w a * ip (X x v) (X x w)=
          X x w a+(if w=v then 24*X x v a else 0) := by
        by_cases r : w=v
        · subst w;rw [ipLine,Dself,ite_eq_left rfl];ring
        have c := starClean g k (p.2.2 k (memArms.mp hk).2).1 v w (memArms.mp hv).2 (memArms.mp hw).2 (Ne.symm r)
        rw [ipLine,c,ite_eq_right r];ring
      rw [sum_congr rfl h,sum_add_distrib,t,sum_ite_eq',ite_eq_left hv];simp
    have h (w : I) (hw : w ∈ arms x l i) : X x w a * ip (X x v) (X x w)=X x w a := by
      rw [ipLine,commonClean g p u (memArms.mp hl).2 (memArms.mp hk).2 (Ne.symm n) hv hw];ring
    rw [sum_congr rfl h,t,ite_eq_right n]
  rw [beamLine,sum_congr rfl z,sum_ite_eq',ite_eq_left hk]
lemma beamNorm (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s) (e : D x i j=18)
    {a : J} (b : ∀ k ∈ arms x i j, vec x (arms x k i) a=0) : ip (beam x i j a) (beam x i j a)=384 := by
  have h (k : I) (hk : k ∈ arms x i j) : (∑ v ∈ arms x k i, X x v a * ip (beam x i j a) (X x v))=96 := by
    have t (v : I) (hv : v ∈ arms x k i) : X x v a * ip (beam x i j a) (X x v)=24 := by
      rw [ipComm,beamTip g p u b hk hv];nlinarith only [Xsq x v a]
    rw [sum_congr rfl t,sum_const,nsmul_eq_mul,sideSize x p (memArms.mp hk).2];decide
  rw [beamLine,sum_congr rfl h,sum_const,nsmul_eq_mul,armSize e p.2.1];decide

end A25.EvenCase