import LeapsInBounds.Proofs.A25.FanSplit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def wingLink (x : Code 54) (i j k : I) : ℤ := if j≠k ∧ ∃ v ∈ arms x k i, ∃ w ∈ arms x j i, 14 ≤ D x v w then 1 else 0

def wingLinks (x : Code 54) (i : I) : ℤ := ∑ j ∈ shell x i 18, ∑ k ∈ shell x i 18, wingLink x i j k

lemma sideLink (g : Good x) (p : fan x i) (e : D x i j=18) (f : D x i k=18)
    (r : signStar x k ≠ signStar x j) : wingLink x i j k=1 := by
  have n : k≠j := by rintro rfl;contradiction
  unfold wingLink;apply ite_eq_left;refine ⟨Ne.symm n,?_⟩
  by_contra! bad;apply r;symm;apply sideCleanEq g p e f n
  intro v hv w hw
  have ne : v≠w := by
    rintro rfl;have := sideOther x p e f n hv;have := (memArms.mp hw).2;omega
  have := g v w ne;have := bad v hv w hw;omega

/-- A cut of the five tip groups accounts for at least eight ordered contacts. -/
theorem fanPairs (g : Good x) (p : fan x i) : 8 ≤ wingLinks x i := by
  classical
  let T := shell x i 18
  obtain ⟨j,e,_⟩ := hitTip g p.2.1 0
  let b (v : I) : ℤ := if signStar x v=signStar x j then 1 else 0
  have t := (shell_card x i 18).trans p.2.1
  have l (v : I) (_ : v ∈ T) : 0 ≤ b v := by unfold b;split <;> decide
  have h (v : I) (_ : v ∈ T) : 0 ≤ 1-b v := by unfold b;split <;> decide
  have a := single_le_sum l (show j ∈ T by simp [T,shell,e])
  have z : b j=1 := by simp [b]
  obtain ⟨k,f,n⟩ := (show ∃ k, D x i k=18 ∧ signStar x k≠signStar x j by
    by_contra! y;exact splitFan g p (signStar x j) y)
  have c := single_le_sum h (show k ∈ T by simp [T,shell,f])
  have d : b k=0 := by simp [b,n]
  have sz : (T.card:ℤ)=5 := t
  rw [d,sum_sub_distrib,sum_const,nsmul_eq_mul,sz] at c
  have cut (v : I) (hv : v ∈ T) (w : I) (hw : w ∈ T) : b v*(1-b w)+(1-b v)*b w ≤ wingLink x i v w := by
    by_cases r : signStar x w=signStar x v
    · have q : b w=b v := by simp only [b,r]
      have lo : 0 ≤ wingLink x i v w := by unfold wingLink;split <;> decide
      rw [q];unfold b;split <;> norm_num <;> exact lo
    rw [sideLink g p (mem_filter.mp hv).2 (mem_filter.mp hw).2 r]
    unfold b;split_ifs <;> decide
  have bound := sum_le_sum (s:=T) (fun v hv => sum_le_sum (s:=T) (cut v hv))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,sz] at bound
  change 8 ≤ ∑ v ∈ T, ∑ w ∈ T, wingLink x i v w
  nlinarith only [a,z,c,bound,mul_nonneg (show 0 ≤ (∑ v ∈ T, b v)-1 by linarith only [a,z]) (show 0 ≤ 4-(∑ v ∈ T, b v) by linarith only [c])]

end A25.EvenCase