import LeapsInBounds.Proofs.A25.Face4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u v : ℤ}

lemma windDiff (x : Code 54) (a b : J) (u v : ℤ) (i : I) :
    wind x a b u v i-wind x a b (-u) (-v) i=
    2*u*signStar x i a+2*v*signStar x i b-4*(u*X x i a+v*X x i b) := by
  have t : wind x a b u v i-wind x a b (-u) (-v) i=2*u*Y x i a+2*v*Y x i b := by
    unfold wind Y vec;rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro j _;unfold face;ring
  rw [t];unfold signStar;ring

lemma windFlip (x : Code 54) (a b : J) (u v : ℤ) :
    (∑ i, face x a b u v i*wind x a b (-u) (-v) i)=∑ i, face x a b (-u) (-v) i*wind x a b u v i := by
  simp only [wind,shell,sum_filter,mul_sum];rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw [Dsymm x j i];split <;> ring

def windFee (x : Code 54) (a b : J) (u v : ℤ) (i : I) :=
  face x a b u v i*wind x a b (-u) (-v) i - face x a b (-u) (-v) i*wind x a b u v i + 20*face x a b (-u) (-v) i
lemma windFeeNN (g : Good x) (a b : J) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) (i : I) : 0 ≤ windFee x a b u v i := by
  have l := faceBounds x a b hu hv i;have r := faceBounds x a b (u:= -u) (v:= -v) (by omega) (by omega) i
  have m := windBounds g a b hu hv i;have n := windBounds g a b (u:= -u) (v:= -v) (by omega) (by omega) i
  unfold windFee;rcases l with l|l <;> rcases r with r|r <;> rw [l,r] <;> omega

def windPin (x : Code 54) (a b : J) (u v : ℤ) (i : I) : Prop :=
  u*X x i a=v*X x i b ∧ u*signStar x i a= -1 ∧ v*signStar x i b= -1

lemma windFeeHigh (g : Good x) (ne : a ≠ b) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1)
    (p : windPin x a b u v i) : 48 ≤ windFee x a b u v i := by
  have w := windDiff x a b u v i
  obtain ⟨h,l,r⟩ := p
  rw [mul_assoc 2 u,mul_assoc 2 v,l,r,h] at w
  have m := windBounds g a b hu hv i
  have t : face x a b u v i=(1+v*X x i b)^2 := by unfold face;rw [h,sq]
  have z : face x a b (-u) (-v) i=(1-v*X x i b)^2 := by unfold face;rw [neg_mul,neg_mul,h];ring
  unfold windFee;rw [t,z]
  rcases facePM x b hv i with d|d
  · rw [d] at w ⊢;norm_num;omega
  have c := faceReturn (u:= -u) (v:= -v) (i:=i) g ne (by omega) (by omega) (by rw [z,d];decide)
  rw [d] at w ⊢;norm_num;omega

end A25.EvenCase