import LeapsInBounds.Proofs.A25.DarkCount4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

def blindMass (x : Code 54) (i : I) := ∑ a, ev x a * blind x i a
lemma blindCell (x : Code 54) (i : I) (a : J) :
    0 ≤ ev x a * blind x i a ∧ ev x a * blind x i a ≤ ev x a ∧ ev x a * blind x i a ≤ blind x i a := by
  have := classVal x a;unfold blind;split <;> omega
lemma blindUpper (g : Good x) (i : I) :
    let K := parityCount x
    let V := deficit x i-residualD x i
    let W := blindMass x i-residualD x i
    0 ≤ V ∧ 4*W ≤ K*V ∧ (9 ≤ K → 5*W ≤ K*V) ∧ (V≤3 → W≤V) ∧ (V≤4 → 4*W≤7*V) := by
  have y : blindMass x i ≤ ∑ a, blind x i a := sum_le_sum fun a _ => (blindCell x i a).2.2
  have b : blindMass x i ≤ parityCount x := sum_le_sum fun a _ => (blindCell x i a).2.1
  have := (activeRange g).1;have := deg_nn x 18 i;have := cap18 g i
  have r := blindCount g (i:=i);unfold deficit at r
  have t := blindOne g (i:=i);have q := blindLeaf g (i:=i)
  dsimp only;unfold deficit residualD
  rcases (show deg x 18 i=0 ∨ deg x 18 i=1 ∨ deg x 18 i=2 ∨ deg x 18 i=3 ∨ deg x 18 i=4 ∨ deg x 18 i=5 by omega) with h|h|h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

lemma blindStore (g : Good x) (T : Finset I) :
    let K := parityCount x
    let V := (∑ v ∈ T, deficit x v)-(∑ v ∈ T, residualD x v)
    let W := (∑ v ∈ T, blindMass x v)-(∑ v ∈ T, residualD x v)
    0 ≤ V ∧ 4*W ≤ K*V ∧ (9 ≤ K → 5*W ≤ K*V) ∧ (V≤3 → W≤V) ∧ (V≤4 → 4*W≤7*V) := by
  have sub (i : I) (hi : i ∈ T) := single_le_sum (s:=T) (f:=fun v => deficit x v-residualD x v)
    (fun v _ => (blindUpper g v).1) hi
  dsimp only;rw [← sum_sub_distrib,← sum_sub_distrib]
  refine ⟨sum_nonneg fun i _ => (blindUpper g i).1,?_,fun k => ?_,fun t => ?_,fun t => ?_⟩
  · rw [mul_sum,mul_sum];exact sum_le_sum fun i _ => (blindUpper g i).2.1
  · rw [mul_sum,mul_sum];exact sum_le_sum fun i _ => (blindUpper g i).2.2.1 k
  · exact sum_le_sum fun i hi => (blindUpper g i).2.2.2.1 ((sub i hi).trans t)
  rw [mul_sum,mul_sum];exact sum_le_sum fun i hi => (blindUpper g i).2.2.2.2 ((sub i hi).trans t)

lemma pairResidual (g : Good x) (e : 20 ≤ D x i j) :
    (∑ v ∈ ({i,j} : Finset I)ᶜ, residualD x v)=(∑ v, residualD x v) ∧
    (∑ v, tired x v) ≤ 2+(∑ v ∈ ({i,j} : Finset I)ᶜ, deficit x v) := by
  have ne : i ≠ j := by rintro rfl;rw [Dself] at e;omega
  have h (v w : I) (e : 20 ≤ D x v w) : residualD x v=0 ∧ tired x v=1 := by
    have d : deg x 18 v≠4 := by intro t;have := fourShort g (i:=v) (by omega) w;omega
    have r : deg x 18 v≠5 := by intro t;have := fourShort g (i:=v) (by omega) w;omega
    simp [residualD,tired,d,r]
  have a := h i j e;have b := h j i (by rw [Dsymm];exact e)
  have p := sum_add_sum_compl ({i,j} : Finset I) (residualD x);have t := sum_add_sum_compl ({i,j} : Finset I) (tired x)
  rw [sum_pair ne,a.1,b.1] at p;rw [sum_pair ne,a.2,b.2] at t
  have z := sum_le_sum (s:=({i,j} : Finset I)ᶜ) fun v _ => show tired x v ≤ deficit x v by
    have := cap18 g v;unfold deficit tired;split <;> omega
  omega

end A25.EvenCase
