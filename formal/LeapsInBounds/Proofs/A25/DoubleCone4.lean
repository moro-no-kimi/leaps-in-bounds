import LeapsInBounds.Proofs.A25.ConeJoin4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma conePair (g : Good x) (i j : I) (r t : ℤ) (lo : 3 ≤ r) (e : gap x i j=t) (m : ℤ) (s : r+t=m) :
    4*(cusp x i+cusp x j) ≤ (weightP x i+weightP x j)^2+(4*r+48-16*m)*(weightP x i+weightP x j)+
      (8*m-24)*(score x i+score x j)+30*(24-8*m)+96*r*t+r^2*(100-4*D x i j)+8*t^3 := by
  let f (v : I) := gap x i v+gap x j v
  have q (a : J) (_ : a ∈ univ) : 0 ≤ r^2*U x i j a^2+2*r*(U x i j a*linX x f a)+linX x f a^2 := by
    nlinarith only [sq_nonneg (r*U x i j a+linX x f a)]
  have l := sum_nonneg q
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,U2,linNorm g] at l
  have p : f i=t ∧ f j=t := by
    have z : gap x i i=0 := by simp [gap]
    have y : gap x j j=0 := by simp [gap]
    simp only [f,gapRev x j i,e,z,y,add_zero,zero_add,and_self]
  have b (v : I) : f v*dot x i v+f v*dot x j v=2*f v+(if i=v then 24*t else 0)+
      (if j=v then 24*t else 0)-4*f v^2 := by
    rw [gapLine g,gapLine g];unfold diagU
    have z (a : I) (ha : f a=t) : (if a=v then 24*t else 0)=24*f v*(if a=v then 1 else 0) := by
      split
      · subst v;rw [ha];ring
      ring
    rw [z i p.1,z j p.2];unfold f;ring
  have w : (∑ v, f v)=weightP x i+weightP x j := sum_add_distrib
  have y : (∑ a, U x i j a*linX x f a)=2*(weightP x i+weightP x j)+48*t-4*∑ v, f v^2 := by
    simp only [U,add_mul,sum_add_distrib,linDot]
    rw [← sum_add_distrib];simp only [b,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,w];ring
  rw [y,w] at l
  have z : (∑ v, gap x i v^2)+(∑ v, gap x j v^2) ≤ ∑ v, f v^2 := by
    rw [← sum_add_distrib];apply sum_le_sum;intro v _;unfold f
    nlinarith only [mul_nonneg (gapNN g i v) (gapNN g j v)]
  have v := coneJoin g i j;rw [e,(weightEq g i).2,(weightEq g j).2] at v
  rw [(weightEq g i).2,(weightEq g j).2] at z
  change cusp x i+cusp x j+_ ≤ cone x f at v
  have rt : t=m-r := by omega
  rw [rt] at l v ⊢;linarith only [v,l,mul_le_mul_of_nonneg_left z (show 0 ≤ 8*r-24 by omega)]

end A25.EvenCase