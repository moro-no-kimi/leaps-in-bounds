import LeapsInBounds.Proofs.A25.DuoTop4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


lemma fullSpoke (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F) : deg x 18 i=4 := by
  have t (v : I) (_ : v ∈ univ) (h : v ∉ F) : E x 18 i v=0 := by
    unfold E;apply ite_eq_right;intro e
    have n : v≠i := by rintro rfl;rw [Dself] at e;omega
    have w := spokeLine g hu p v
    rw [ite_eq_right n,ite_eq_right h,gapRev x v i,gapAt18 e] at w
    have := sum_nonneg (s:=F) fun k _ => gapNN g v k;split at w <;> omega
  unfold deg;rw [← sum_subset (subset_univ F) t]
  rw [sum_congr rfl (fun v hv => show E x 18 i v=1 by rw [E,ite_eq_left (spokeTip g hu p v hv)]),sum_const,p.m];decide

def rebate (x : Code 54) (a : J) (u : ℤ) (v : I) :=
  max 0 (sixPay x a u v-(if deg x 18 v ≤ 3 then 1 else 0))
lemma rebateNN (x : Code 54) (a : J) (u : ℤ) (v : I) : 0 ≤ rebate x a u v := le_max_left _ _
lemma rebateLe (x : Code 54) (a : J) (u : ℤ) (v : I) : rebate x a u v ≤ sixPay x a u v := by
  have := sixNN x a u v;unfold rebate;split <;> omega
lemma rebateSix (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j)
    (m : C.card=6) (b : (bank x a u).card=28) : 10 ≤ ∑ v ∈ C, rebate x a u v := by
  have y := (localSix g hu p l m b).2
  have u0 := sum_le_sum (s:=C) fun v _ => show sixPay x a u v-(if deg x 18 v ≤ 3 then 1 else 0) ≤ rebate x a u v from le_max_right _ _
  rw [sum_sub_distrib] at u0;omega

lemma rebateShard (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : (bank x a u).card=28)
    (z : (∑ i, residualD x i)=0) : 8 ≤ (C.card:ℤ)+(∑ i ∈ C, shut x a u i)+
      (if 10 ≤ (∑ i ∈ C, rebate x a u i) then 2 else 0) := by
  have b := sum_nonneg (s:=C) fun v _ => shutNN x a u v
  have t := (shardFour g hu p).1
  by_cases y : C.card=4
  · rw [sum_congr rfl (fun i hi => shutOne (blockedFour g hu p y i hi)),sum_const,nsmul_eq_mul];split <;> omega
  by_cases d : C.card=5
  · obtain ⟨i,_,l⟩ := fiveSpoke g hu p d
    have w0 := single_le_sum (f:=residualD x) (fun v _ => residualNN x v) (mem_univ i)
    rw [residualD,ite_eq_left (fullSpoke g hu l)] at w0;omega
  by_cases k : C.card=6
  · rcases doubleHeavy g hu p k with ⟨f,r,l⟩|⟨i,hi,j,hj,ne,s,t⟩
    · rw [ite_eq_left (rebateSix g hu r l k m)];omega
    have o := sum_le_sum_of_subset_of_nonneg (f:=shut x a u) (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,hi,hj])
      (fun k _ _ => shutNN x a u k)
    rw [sum_pair ne,shutOne (blockedHeavy g hu p hi s),shutOne (blockedHeavy g hu p hj t)] at o;split <;> omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · have := cappedGap g hu p l;split <;> omega
  push Not at l;obtain ⟨i,hi,h⟩ := l
  have f := single_le_sum (f:=shut x a u) (fun k _ => shutNN x a u k) hi
  rw [shutOne (blockedHeavy g hu p hi h)] at f;split <;> omega

end A25.EvenCase
