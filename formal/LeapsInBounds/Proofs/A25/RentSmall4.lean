import LeapsInBounds.Proofs.A25.Rent4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma levySpoke (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F)
    (b : (bank x a u).card ≤ 28) : 24 ≤ ∑ k ∈ insert i F, levy x k a := by
  have y (v : I) (hv : v ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ F, (E x 18 v j+E x 14 v j) := by
    have h := mem_compl.mp hv
    have t := spokeLine g hu p v
    rw [ite_eq_right (show v≠i by rintro rfl;exact h p.here),ite_eq_right (show v∉F from fun z => h (p.side z)),ite_eq_right h] at t
    exact oddToken g F v _ t (gapNN g v i)
  have l := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at l
  have r (j : I) (hj : j ∈ F) : (∑ v ∈ (bank x a u)ᶜ, (E x 18 v j+E x 14 v j)) ≤ 4+deg x 14 j := by
    have t (k : ℤ) : (∑ v ∈ bank x a u, E x k j v)+(∑ v ∈ (bank x a u)ᶜ, E x k j v)=deg x k j := sum_add_sum_compl _ _
    have h := single_le_sum (f:=E x 18 j) (fun v _ => eNonneg x 18 j v) p.here
    rw [Esymm x 18 j i,E,ite_eq_left (spokeTip g hu p j hj)] at h
    rw [sum_congr rfl (fun v _ => by rw [Esymm x 18 v j,Esymm x 14 v j]),sum_add_distrib]
    have := sum_nonneg (s:=bank x a u) fun v _ => eNonneg x 14 j v
    have c := t 14;have d := t 18;have w := cap18 g j;linarith! only [this,h,c,d,w]
  have o := l.trans (sum_le_sum r);rw [sum_add_distrib,sum_const,nsmul_eq_mul,p.m] at o
  have k (j : I) (hj : j ∈ F) : 2*deg x 14 j ≤ levy x j a := by
    have := levyMin g (spokeSolo g hu p j (mem_insert_of_mem hj)) a;have := defPos4 g j;omega
  have q := sum_le_sum k;rw [← mul_sum] at q
  have e (v : I) (n : v ∉ bank x a u) : D x i v < 18 := by
    have t := spokeLine g hu p v
    have ne : i≠v := by rintro rfl;exact n p.here
    rw [ite_eq_right (Ne.symm ne),ite_eq_right (show v∉F from fun z => n (p.side z)),ite_eq_right n,gapRev x v i,gap,ite_eq_right ne] at t
    have := sum_nonneg (s:=F) fun j _ => gapNN g v j;omega
  have := blindCap g (blindTip p.here e);have := deg_nn x 14 i
  have z := levyMin g (spokeSolo g hu p i (mem_insert_self _ _)) a
  rw [sum_insert p.n];unfold deficit at z;omega

lemma levyInside (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C)
    (t : ∀ j ∉ bank x a u, D x i j < 18) (e : 20 ≤ D x i j) : j ∈ C ∧ 8 ≤ levy x i a ∧ 8 ≤ levy x j a := by
  have hj : j ∈ bank x a u := by by_contra n;have := t j n;omega
  have d : deg x 18 i=0 := by
    apply sum_eq_zero;intro k _;unfold E;split
    · rename_i h
      have hk : k ∈ bank x a u := by by_contra n;have := t k n;omega
      have n : j≠k := by rintro rfl;omega
      have := rim (p.sub hi) hj hk;have := g _ _ n;omega
    rfl
  have m : deg x 18 j ≤ 3 := by
    have n : i≠j := by rintro rfl;rw [Dself] at e;omega
    have := lengths g i j n
    by_cases l : D x i j=20
    · exact (biasedFar g (show D x j i=20 by rw [Dsymm,l])).1
    have := (farIso g (show 20 ≤ D x j i by rw [Dsymm];exact e)).2.1 (by rw [Dsymm];omega);omega
  obtain ⟨t1,t2⟩ := levyClosed g e (p.sub hi) hj
  rw [t1,t2,duplex,ite_eq_left (show deg x 18 i+deg x 18 j≤3 by omega)]
  exact ⟨inShard g hu p hi hj (by omega),le_max_left _ _,le_max_left _ _⟩

lemma levyBlind (g : Good x) (z : ∀ j, D x i j<20) (t : blind x i a=1) :
    8 ≤ levy x i a ∧ (deg x 18 i≠4 → 16 ≤ levy x i a) := by
  have := blindCap g t;have := deg_nn x 14 i
  rw [levySolo z,singleRent,shade,t];unfold deficit;split <;> omega

end A25.EvenCase
