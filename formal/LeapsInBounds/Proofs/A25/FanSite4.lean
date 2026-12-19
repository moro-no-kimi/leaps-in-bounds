import LeapsInBounds.Proofs.A25.FanSide4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def uniformTips (x : Code 54) (i : I) (s : J → ℤ) : Prop := ∀ j, D x i j=18 → signStar x j=s
lemma commonClean (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s)
    (e : D x i j=18) (f : D x i k=18) (n : k≠j) {v w : I} (a : v ∈ arms x k i) (b : w ∈ arms x j i) :
    D x v w=12 := by
  have h := sideHit g (p.2.2 k f).1 (show D x v k=18 by rw [Dsymm];exact (memArms.mp a).2)
  rw [u k f,← u j e,sideDot x e,ipLine,ipLine,Dsymm x v j,sideOther x p e f n a,Dsymm x v i,
    armDist g (show D x k i=18 by rw [Dsymm,f]) (p.2.2 k f).1 a] at h
  have z : v ∉ arms x j i := by intro t;have := (memArms.mp t).2;have := sideOther x p e f n a;omega
  have l := rowDrop g z b;rw [dot_dist,sideSize x p e] at l
  have ne : v≠w := by rintro rfl;contradiction
  have := g v w ne
  change 2*(25-2*(12:ℤ))+(25-2*12)+(∑ t ∈ arms x j i, dot x v t)=7 at h
  omega
lemma commonHit (p : fan x i) {s : J → ℤ} (u : uniformTips x i s) (e : D x i j=18) : ip s (X x j)= -5 := by
  rw [ipComm,← u j e,sideRoot x (p.2.2 j e).1]
lemma commonPrivate (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s) :
    ∃ a, s a= -X x i a ∧ Y x i a= -3*X x i a := by
  obtain ⟨j,e,_⟩ := hitTip g p.2.1 0
  have z : ip (X x i) s=7 := by rw [← u j e,sideHit g (p.2.2 j e).1 e]
  have v : ip (X x i) (signStar x i)= -5 := sideRoot x p.2.1
  have w : ip s (signStar x i)= -11 := by
    have h (k : I) (hk : k ∈ shell x i 18) : ip s (X x k)= -5 := commonHit p u (mem_filter.mp hk).2
    have r : ip s (signStar x i) = 2*ip s (X x i)+ip s (vec x (shell x i 18)) := by
      simp only [ip,signStar,Y,mul_add,mul_left_comm (s _) (2:ℤ),sum_add_distrib,← mul_sum]
    rw [r,vein,sum_congr rfl h,sum_const,nsmul_eq_mul,shell_card,p.2.1,ipComm s (X x i),z];decide
  by_contra! bad
  have h (a : J) (_ : a ∈ univ) : (X x i a-s a)*(X x i a-signStar x i a)=0 := by
    have b : s a=1 ∨ s a= -1 := by rw [← u j e];exact starPM g (p.2.2 j e).1 a
    have := sat18 g p.2.1 a;have := bad a
    rcases (show X x i a=s a ∨ X x i a=signStar x i a by unfold signStar;have := Xpm x i a;omega) with r|r <;> simp only [r,sub_self,zero_mul,mul_zero]
  have t := sum_eq_zero h
  have l : ip s (X x i)=7 := by rw [ipComm,z]
  have n := ipLine x i i;rw [Dself] at n
  simp only [sub_mul,mul_sub,sum_sub_distrib] at t
  unfold ip at z v w l n;omega
lemma privateArm (g : Good x) (p : fan x i) {s : J → ℤ} (u : uniformTips x i s) :
    ∃ (a : J) (j : I), D x i j=18 ∧ s a= -X x i a ∧ vec x (arms x i j) a= -4*X x i a ∧
      ∀ k ∈ arms x i j, vec x (arms x k i) a=0 := by
  obtain ⟨a,sa,ya⟩ := commonPrivate g p u
  obtain ⟨j,e,l⟩ := hitTip g p.2.1 a
  have m : X x j a=X x i a := by
    unfold ribbon at l;rw [ya] at l;have := Xpm x j a
    rcases Xpm x i a with q|q <;> rw [q] at l ⊢ <;> omega
  have t : vec x (arms x i j) a= -4*X x i a := by
    have v := sideSum x (show D x j i=18 by rw [Dsymm,e]) a;unfold signStar at v;omega
  refine ⟨a,j,e,sa,t,?_⟩;intro k hk
  have z := u k (memArms.mp hk).2
  have y := sideSum x (memArms.mp hk).2 a;rw [z,sa] at y
  have r : ∑ v ∈ (arms x i j).erase k, X x v a= -4*X x i a-X x k a := by rw [sum_erase_eq_sub hk];unfold vec at t;omega
  have sz : (((arms x i j).erase k).card:ℤ)=3 := by
    rw [card_erase_of_mem hk];have := armSize e p.2.1;omega
  have l := sum_le_sum (s:=(arms x i j).erase k) (fun v _ => show -1 ≤ X x v a by have := Xpm x v a;omega)
  have h := sum_le_sum (s:=(arms x i j).erase k) (fun v _ => show X x v a ≤ 1 by have := Xpm x v a;omega)
  rw [sum_const,nsmul_eq_mul,sz,r] at l h
  have := Xpm x i a;have := Xpm x k a;omega

end A25.EvenCase