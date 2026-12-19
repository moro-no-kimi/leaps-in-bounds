import LeapsInBounds.Proofs.A25.FarResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def cone (x : Code 54) (f : I → ℤ) := ∑ a, ∑ b, f a * gap x a b * f b
def cusp (x : Code 54) (i : I) := cone x (gap x i)
def linX (x : Code 54) (f : I → ℤ) (a : J) := ∑ i, f i*X x i a
lemma linDot (x : Code 54) (f : I → ℤ) (i : I) :
    (∑ a, X x i a * linX x f a) = ∑ v, f v * dot x i v := by
  simp only [linX,dot,mul_sum];rw [sum_comm];apply sum_congr rfl;intro v _;apply sum_congr rfl;intro a _;ring
lemma linNorm (g : Good x) (f : I → ℤ) :
    (∑ a, linX x f a ^2) = (∑ i, f i)^2+24*(∑ i, f i^2)-4*cone x f := by
  have h : (∑ a, linX x f a^2)=∑ i, ∑ j, f i*f j*dot x i j := by
    simp only [sq,linX,sum_mul_sum];simp only [dot,mul_sum];rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
    apply sum_congr rfl;intro j _;apply sum_congr rfl;intro a _;ring
  have z (i j : I) : f i*f j*dot x i j=f i*f j+(if i=j then 24*f i^2 else 0)-4*(f i*gap x i j*f j) := by
    rw [gapLine g];unfold diagU;split
    · subst j;ring
    ring
  simp only [h,z,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul]
  unfold cone;ring
lemma cuspSum (x : Code 54) : ∑ i, cusp x i=cyc (gap x) (gap x) (gap x) := by
  unfold cyc cusp cone;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
  rw [gapRev x i k]

def weightP (x : Code 54) (i : I) := ∑ v, gap x i v
lemma weightEq (g : Good x) (i : I) : 4*weightP x i=78-H x i ∧
    (∑ v, gap x i v ^ 2)=2*weightP x i+15-score x i := by
  have t := sumDot x i
  simp only [gapLine g,diagU,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  have z (j : I) : gap x i j^2=2*gap x i j+3*E x 18 i j-E x 14 i j+8*E x 20 i j+15*E x 22 i j+24*E x 24 i j := by
    by_cases n : i=j
    · subst j;norm_num [gap,E,Dself]
    rcases lengths g i j n with y|y|y|y|y|y|y <;> norm_num [gap,E,n,y]
  constructor
  · unfold weightP;unfold I at *;omega
  simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum];unfold score deg weightP;ring
lemma coneRow (g : Good x) (i : I) :
    4*cusp x i ≤ (weightP x i)^2-64*weightP x i+1000+40*score x i := by
  let f := gap x i
  have q (a : J) (_ : a ∈ univ) : 0 ≤ 64+16*(X x i a*linX x f a)+linX x f a^2 := by
    nlinarith only [sq_nonneg (8*X x i a+linX x f a),Xsq x i a]
  have l := sum_nonneg q
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,linDot,linNorm g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  have z (j : I) : f j*dot x i j=f j-4*f j^2 := by
    by_cases n : i=j
    · subst j;simp [f,gap]
    rw [gapLine g];unfold diagU;rw [ite_eq_right n];unfold f;ring
  simp only [z,sum_sub_distrib,← mul_sum] at l
  have r := (weightEq g i).2;unfold f at l;unfold weightP at r ⊢;unfold cusp;unfold I at *;rw [r] at l;norm_num at l;linarith only [l]

end A25.EvenCase