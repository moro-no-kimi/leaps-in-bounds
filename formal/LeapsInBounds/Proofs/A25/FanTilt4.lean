import LeapsInBounds.Proofs.A25.FanBeam4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def braceFan (x : Code 54) (i j : I) (s : J → ℤ) (a : J) := X x i a+vec x (arms x i j) a+s a
lemma braceLine (x : Code 54) (i j : I) (s f : J → ℤ) :
    ip f (braceFan x i j s) = ip f (X x i)+(∑ k ∈ arms x i j, ip f (X x k))+ip f s := by
  rw [← vein];simp only [ip,braceFan,mul_add,sum_add_distrib]
lemma braceNorm (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s) (e : D x i j=18) :
    ip (braceFan x i j s) (braceFan x i j s) ≤ 48 := by
  have a := vecBound g (arms x i j);rw [armSize e p.2.1] at a
  have aa : ip (vec x (arms x i j)) (vec x (arms x i j)) ≤ 112 := by simp only [sq] at a;exact a
  have l : ip (X x i) (vec x (arms x i j))= -44 := by
    unfold ip;rw [rowVec];exact (armDot g e p.2.1).1
  have t : ip s (vec x (arms x i j))= -20 := by
    rw [vein,sum_congr rfl (fun k hk => commonHit p u (memArms.mp hk).2),sum_const,nsmul_eq_mul,armSize e p.2.1];decide
  have v := (p.2.2 j e).1
  have f : ip (X x i) s=7 := by rw [← u j e,sideHit g v e]
  have m : ip s s=25 := by rw [← u j e,sideNorm g v]
  unfold braceFan;rw [threeIp,ipLine,Dself,ipComm (vec x (arms x i j)) s];omega
lemma braceBeam (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s)
    {a : J} (b : ∀ k ∈ arms x i j, vec x (arms x k i) a=0) : ip (beam x i j a) (braceFan x i j s)=0 := by
  have q (k : I) (hk : k ∈ arms x i j) : ip (beam x i j a) (X x k)=0 := by
    rw [ipComm];apply beamZero b;intro l hl
    by_cases n : l=k
    · subst l;refine ⟨-11,fun v hv => ?_⟩;rw [ipLine,(memArms.mp hv).2];decide
    refine ⟨1,fun v hv => ?_⟩;rw [ipLine,sideOther x p (memArms.mp hk).2 (memArms.mp hl).2 n hv];decide
  have h : ip (X x i) (beam x i j a)=0 := by
    apply beamZero b;intro k hk;refine ⟨1,fun v hv => ?_⟩;have e := (memArms.mp hk).2
    rw [ipLine,armDist g (show D x k i=18 by rw [Dsymm,e]) (p.2.2 k e).1 hv];decide
  have w : ip s (beam x i j a)=0 := by
    apply beamZero b;intro k hk;refine ⟨7,fun v hv => ?_⟩;have e := (memArms.mp hk).2
    rw [ipComm,← u k e,sideHit g (p.2.2 k e).1 (show D x v k=18 by rw [Dsymm,(memArms.mp hv).2])]
  rw [braceLine,sum_eq_zero q,ipComm _ (X x i),ipComm _ s,h,w];decide
lemma braceTail (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s) (e : D x i j=18)
    {a : J} (b : ∀ k ∈ arms x i j, vec x (arms x k i) a=0) {w : I} (h : D x i w=16) :
    ip (X x w) (braceFan x i j s)= -4 ∧ ip (X x w) (beam x i j a)=0 := by
  have z (k : I) (f : D x i k=18) (v : I) (hv : v ∈ arms x k i) : ip (X x w) (X x v)=1 := by
    rw [ipLine,(p.2.2 k f).2 v hv w (.inr h)];decide
  have d (k : I) (f : D x i k=18) : ip (X x w) (X x k)=1 := by
    rw [ipLine,Dsymm,fullCross g p.2.1 p.1 f h];decide
  constructor
  · rw [braceLine,sum_congr rfl (fun k hk => d k (memArms.mp hk).2),sum_const,nsmul_eq_mul,armSize e p.2.1,
      ← u j e,sideDot x e,d j e,sum_congr rfl (z j e),sum_const,nsmul_eq_mul,sideSize x p e,ipLine,Dsymm,h];decide
  exact beamZero b _ (fun k hk => ⟨1,z k (memArms.mp hk).2⟩)

end A25.EvenCase