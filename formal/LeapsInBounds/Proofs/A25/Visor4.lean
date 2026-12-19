import LeapsInBounds.Proofs.A25.RayCost4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

variable {r : ℤ}
noncomputable def visor (x : Code 54) (r : ℤ) (i : I) (a : J) : ℤ :=
  2*ray x i a+(2*zen x i+r*deg x 22 i)*Z x i (mate x i) a
lemma visorNN (x : Code 54) (hr : 0 ≤ r) (i : I) (a : J) : 0 ≤ visor x r i a := by
  have := rayNN x i a;have := zenNN x i;have := deg_nn x 22 i
  unfold visor Z;split <;> simp only [mul_zero,mul_one] <;> nlinarith
lemma visorTotal (g : Good x) (r : ℤ) :
    (∑ a, ∑ i, visor x r i a) = 2*((∑ v, rays x v)+5*(∑ v, zen x v))+3*r*N x 22 := by
  have t (i : I) (_ : i ∈ univ) : (∑ a, visor x r i a)=2*rays x i+10*zen x i+3*r*deg x 22 i := by
    unfold visor rays;rw [sum_add_distrib,← mul_sum,← mul_sum,sizeZ]
    rcases matchCases x i with ⟨m,z⟩|e
    · rw [(slackSolo z m).2.2,zen,m,Dself];norm_num
    rcases farKind g e with h|h
    · rw [h,(slack20 g h).2.2];ring
    rw [zen,h];norm_num;ring
  rw [sum_comm,sum_congr rfl t,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum];unfold N;ring
lemma visorSolo (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28)
    (hi : i ∈ bank x a u) (h : blocked x a u i) (z : mate x i=i) (r : ℤ) :
    2 ≤ visor x r i a := by
  have t := blindTip hi h;have c := blindCap g t
  have y : tollRay x ≤ deficit x i := by
    by_cases d : deg x 18 i=4
    · have := blockedRate g hu m hi h d;unfold tollRay deficit;split <;> omega
    unfold tollRay deficit;split <;> omega
  rcases matchCases x i with ⟨_,s⟩|e
  · rw [visor,ray,ite_eq_left ⟨z,y⟩,t,(slackSolo s z).2.2,zen,z,Dself];norm_num
  rw [z,Dself] at e;omega
lemma visorShort (g : Good x) (e : D x i (mate x i)=20) (hi : i ∈ bank x a u) (h : blocked x a u i) (r : ℤ) :
    2 ≤ visor x r i a := by
  obtain ⟨d,y⟩ := blockedPair g e.ge hi h
  rw [visor,zen,ite_eq_left ⟨e,d⟩,Z,ite_eq_left y,(slack20 g e).2.2,mul_zero];have := rayNN x i a;omega
lemma visorLong (g : Good x) (e : D x i (mate x i)=22) (y : x i a=x (mate x i) a) (r : ℤ) :
    r ≤ visor x r i a := by
  rw [visor,Z,ite_eq_left y,(slack22 g e).2.2];have := zenNN x i;have := rayNN x i a;omega

end A25.EvenCase
