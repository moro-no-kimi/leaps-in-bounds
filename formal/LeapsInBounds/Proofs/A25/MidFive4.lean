import LeapsInBounds.Proofs.A25.MidCommon4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma midClasp (g : Good x) (e : D x i j=20) (hu : u=1 ∨ u= -1) (hj : j ∈ bank x a u)
    (p : shard x a u C w) (hi : i ∈ C) : j ∈ C := by
  by_contra z
  have v := shardWall g hu p hj z hi
  have ne : j≠i := by rintro rfl;rw [Dself] at e;omega
  rw [gap,ite_eq_right ne,Dsymm,e] at v;contradiction
lemma noFiveMarked (g : Good x) (n : N x 18=264) (e : D x i j=20) (d : deg x 18 i+deg x 18 j=5)
    (bi : 3 ≤ deg x 14 i) : False := by
  obtain ⟨a,u,hu,l,m,hi,hj⟩ := midCommon g n e d
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have f : D x j i=20 := by rw [Dsymm,e]
  have di := (biasedFar g e).1;have dj := (biasedFar g f).1
  have b : 5 ≤ deg x 14 i+deg x 14 j := by
    have := sharp20 g e d;have := flatSum g i j;have v := (isoInfo g e.ge).1 e;have z := (isoInfo g f.ge).1 f
    norm_num at v z;omega
  let P (v : I) := sixPay x a u v-(if i=v then 2 else 0)
  let Q (v : I) := midPay x a u v-(if i=v then 1 else 0)
  have pn (v : I) : 0 ≤ P v := by
    unfold P;split
    · subst v;have := (exitPos x a u i).1;have := residualNN x i;unfold sixPay offCost;omega
    exact sub_nonneg.mpr (sixNN x a u v)
  have qn (v : I) : 0 ≤ Q v := by have y := pn v;have := sixLe x a u v;unfold P at y;unfold Q;split_ifs at y ⊢ <;> omega
  have six (C : Finset I) (hc : groupSix x a u C) : 10 ≤ ∑ v ∈ C, P v := by
    obtain ⟨c,w,p⟩ := hc
    obtain ⟨y,r⟩ := midSix g hu p l c m
    unfold P;rw [sum_sub_distrib,sum_ite_eq];split
    · rename_i h;have z := midClasp g e hu hj p h
      have o := sum_le_sum_of_subset_of_nonneg (f:=fun v => if deg x 18 v ≤ 3 then (1:ℤ) else 0)
        (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,h,z]) (fun _ _ _ => by split <;> decide)
      rw [sum_pair ne,ite_eq_left di,ite_eq_left dj] at o;linarith! only [o,r]
    omega
  have cost (C : Finset I) (w : I → ℤ) (p : shard x a u C w) (c : C.card ≤ 8) :
      16 ≤ (C.card:ℤ)+(∑ v ∈ C, Q v) := by
    rcases shardGap g hu p l with r|r
    · have w0 := (six C ⟨r,w,p⟩).trans (sum_le_sum (s:=C) (fun v _ => show P v ≤ Q v by
        unfold P Q;have := sixLe x a u v;split <;> omega));omega
    have y := midEight g (midLow g n e (.inr ⟨hi,hj⟩)) hu p l (by omega)
    unfold Q;rw [sum_sub_distrib,sum_ite_eq];split
    · rename_i h;have z := midClasp g e hu hj p h
      have o := sum_le_sum_of_subset_of_nonneg (f:=midPay x a u) (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,h,z])
        (fun v _ _ => midNN x a u v)
      rw [sum_pair ne] at o
      have v (k : I) (t : deg x 18 k ≤ 3) : deg x 14 k+2 ≤ midPay x a u k := by
        unfold midPay offCost tired;have := (exitPos x a u k).1;split <;> omega
      have := v i di;have := v j dj;omega
    omega
  have o := midPack g hu l m P Q pn qn six cost
  have v := sum_le_sum_of_subset_of_nonneg (f:=tired x) (subset_univ (bank x a u)) (fun i _ _ => tiredNN x i)
  have z := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun i _ _ => residualNN x i)
  obtain ⟨t,k⟩ := (midTotal g n e).2.2;have := offBound x a u;have := (midStart g n).2.2.2.1
  unfold P Q sixPay midPay at o;simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left hi] at o;omega

end A25.EvenCase