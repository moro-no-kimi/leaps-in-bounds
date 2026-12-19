import LeapsInBounds.Proofs.A25.ConeResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma vein (x : Code 54) (f : J → ℤ) (T : Finset I) :
    ip f (vec x T) = ∑ v ∈ T, ip f (X x v) := by
  simp only [ip,vec,mul_sum];rw [sum_comm]
lemma sideSum (x : Code 54) (e : D x i j=18) (a : J) :
    signStar x j a=2*X x j a + X x i a + vec x (arms x j i) a := by
  have h : i ∈ shell x j 18 := by simp [shell,Dsymm x j i,e]
  unfold signStar Y vec arms;rw [sum_erase_eq_sub h];ring
lemma sideDot (x : Code 54) (e : D x i j=18) (f : J → ℤ) :
    ip f (signStar x j)=2*ip f (X x j)+ip f (X x i)+∑ v ∈ arms x j i, ip f (X x v) := by
  rw [← vein];simp only [ip,sideSum x e,mul_add,mul_left_comm (f _) (2:ℤ),sum_add_distrib,← mul_sum]
lemma sideRoot (x : Code 54) (q : deg x 18 j=5) : ip (X x j) (signStar x j)= -5 := by
  have e (v : I) (hv : v ∈ shell x j 18) : dot x j v= -11 := by rw [dot_dist,(mem_filter.mp hv).2];decide
  have t : ip (X x j) (Y x j)= -55 := by rw [ipShell,sum_congr rfl e,sum_const,nsmul_eq_mul,shell_card,q];decide
  have m : ip (X x j) (signStar x j) = 2*ip (X x j) (X x j)+ip (X x j) (Y x j) := by
    simp only [ip,signStar,mul_add,mul_left_comm (X x j _) (2:ℤ),sum_add_distrib,← mul_sum]
  rw [m,t,ipLine,Dself];decide
lemma sideHit (g : Good x) (q : deg x 18 j=5) (e : D x i j=18) : ip (X x i) (signStar x j)=7 := by
  rw [sideDot x e,ipLine,ipLine,e,Dself]
  change 2*(25-2*(18:ℤ))+(25-2*0)+(∑ v ∈ arms x j i, dot x i v)=7
  rw [(armDot g (show D x j i=18 by rw [Dsymm,e]) q).2];decide
lemma sideNorm (g : Good x) (q : deg x 18 j=5) : ip (signStar x j) (signStar x j)=25 := by
  have l (a : J) (_ : a ∈ univ) : signStar x j a * signStar x j a=1 := by
    rcases starPM g q a with r|r <;> rw [r] <;> decide
  unfold ip;rw [sum_congr rfl l];simp
lemma sideEqual {f h : J → ℤ} (a : ip f f=25) (b : ip h h=25) (c : ip f h=25) : f=h := by
  have m : ∑ v, (f v-h v)^2=0 := by
    simp only [sub_sq]
    simp only [sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
    unfold ip at a b c;omega
  funext v
  have t := single_le_sum (s:=univ) (f:=fun w => (f w-h w)^2) (fun w _ => sq_nonneg _) (mem_univ v)
  nlinarith only [m,t]
lemma sideSize (x : Code 54) (p : fan x i) (e : D x i j=18) : ((arms x j i).card:ℤ)=4 :=
  armSize (by rw [Dsymm,e]) (p.2.2 j e).1
lemma sideTeam (g : Good x) (p : fan x i) (e : D x i j=18) (f : D x i k=18) (n : k≠j) :
    ip (X x k) (signStar x j)= -5 := by
  have h (v : I) (hv : v ∈ arms x j i) : ip (X x k) (X x v)=1 := by
    rw [ipLine,(p.2.2 j e).2 v hv k (.inl (memArms.mpr ⟨n,f⟩))];decide
  rw [sideDot x e,ipLine,ipLine,starClean g i p.2.1 k j f e n,Dsymm x k i,f,sum_congr rfl h,sum_const,
    nsmul_eq_mul,sideSize x p e];decide
lemma sideOther (x : Code 54) (p : fan x i) (e : D x i j=18) (f : D x i k=18) (n : k≠j)
    {v : I} (a : v ∈ arms x k i) : D x j v=12 := (p.2.2 k f).2 v a j (.inl (memArms.mpr ⟨n.symm,e⟩))
lemma sideCleanEq (g : Good x) (p : fan x i) (e : D x i j=18) (f : D x i k=18) (n : k≠j)
    (z : ∀ v ∈ arms x k i, ∀ u ∈ arms x j i, D x v u=12) : signStar x j=signStar x k := by
  have q := (p.2.2 j e).1;have r := (p.2.2 k f).1
  have h (v : I) (hv : v ∈ arms x k i) : ip (signStar x j) (X x v)=7 := by
    have t (u : I) (hu : u ∈ arms x j i) : ip (X x v) (X x u)=1 := by rw [ipLine,z v hv u hu];decide
    rw [ipComm,sideDot x e,ipLine,ipLine,Dsymm x v j,sideOther x p e f n hv,Dsymm x v i,
      armDist g (show D x k i=18 by rw [Dsymm,f]) r hv,sum_congr rfl t,sum_const,nsmul_eq_mul,sideSize x p e];decide
  apply sideEqual (sideNorm g q) (sideNorm g r)
  rw [sideDot x f,ipComm _ (X x k),ipComm _ (X x i),sideTeam g p e f n,sideHit g q e,sum_congr rfl h,
    sum_const,nsmul_eq_mul,sideSize x p f];decide

end A25.EvenCase