import LeapsInBounds.Proofs.A25.FaultForm4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {f h : J → ℤ}
lemma faultSlot (p : OneFault x a b f h) (i : I) :
    f a*pulse x i a=2*(ip (X x i) f-1+2*(1-f b*X x i b)) ∧
    f b*pulse x i b=2*(ip (X x i) f-1+2*(1-f a*X x i a)) := by
  have l := faultPulse p i (markAt f a);have r := faultPulse p i (markAt f b)
  rw [ipComm,markLine,ipComm (markAt f _) f,markLine,ipComm (markAt f _) h,markLine] at l r
  simp [markAt,p.ne,Ne.symm p.ne,p.za,p.zb] at l r
  rcases p.left with v|v <;> rcases p.right with w|w <;> rw [v,w] at l r ⊢ <;> constructor <;> linarith only [l,r]
lemma faultSquare (p : OneFault x a b f h) (i : I) :
    let u := ip (X x i) f
    let v := ip (X x i) h
    let r := f a*X x i a+f b*X x i b
    ip (pulse x i) (pulse x i)=4*(ip f f*(u-1)^2+(25-ip f f)*v^2+4*(u+1)*(2-r)) := by
  dsimp only
  have hf := faultPulse p i f;have hh := faultPulse p i h
  rw [p.orth] at hf
  rw [ipComm h f,p.orth,p.za,p.zb,show ip h h=25-ip f f by have := p.sizes;omega] at hh
  obtain ⟨la,lb⟩ := faultSlot p i
  rw [faultPulse p,ipComm (pulse x i) f,ipComm (pulse x i) h,hf,hh,la,lb]
  rcases p.left with y|y <;> rcases p.right with z|z <;> rw [y,z] <;>
    rcases Xpm x i a with m|m <;> rcases Xpm x i b with n|n <;> rw [m,n] <;> ring
lemma faultLinear (p : OneFault x a b f h) (i : I) :
    let u := ip (X x i) f
    let v := ip (X x i) h
    let r := f a*X x i a+f b*X x i b
    ip (X x i) (pulse x i)=2*((u-1)*u+v^2+4+2*r-2*r^2) := by
  dsimp only;rw [faultPulse p]
  have l : (f a*X x i a)^2=1 := by rw [mul_pow,Xsq];rcases p.left with e|e <;> rw [e] <;> decide
  have r : (f b*X x i b)^2=1 := by rw [mul_pow,Xsq];rcases p.right with e|e <;> rw [e] <;> decide
  nlinarith only [l,r]

end A25.EvenCase