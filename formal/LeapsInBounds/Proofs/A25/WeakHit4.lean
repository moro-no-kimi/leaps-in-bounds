import LeapsInBounds.Proofs.A25.Lapse4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma shortLengths (g : Good x) (short : ∀ i j, D x i j<20) (i j : I) :
    i=j ∨ D x i j=12 ∨ D x i j=14 ∨ D x i j=16 ∨ D x i j=18 := by
  by_cases n : i=j
  · exact .inl n
  have := lengths g i j n;have := short i j;omega

lemma weakFourHit (g : Good x) (short : ∀ i j, D x i j<20) (hi : i ∈ C) (t : ∑ k ∈ C, gap x j k=4) (e : D x j i=18) :
    paysHit x C C i j := by
  rw [← add_sum_erase _ _ hi,gapAt18 e] at t
  have v (k : I) (hk : k ∈ C.erase i) : gap x j k≤1 := by
    have := single_le_sum (f:=gap x j) (fun v _ => gapNN g j v) hk;omega
  refine ⟨e,?_,?_⟩
  · intro k hk l;by_contra n;have := v k (mem_erase.mpr ⟨n,hk⟩);rw [gapAt18 l] at this;omega
  by_contra! h
  have l (k : I) (hk : k ∈ C.erase i) : gap x j k=0 := by
    have z := h k (mem_of_mem_erase hk);have w := v k hk
    rcases shortLengths g short j k with n|n|n|n|n
    · simp [n,gap]
    all_goals by_cases hne : j=k <;> simp [gap,hne] at w ⊢; omega
  rw [sum_eq_zero l] at t;omega


lemma weakHalfHit (g : Good x) (short : ∀ i j, D x i j<20) (di : deg x 18 i=5) (l : lapse x a u i<2) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (s : F ⊆ C) (b : F.card=4) (z : ∀ i ∈ C, 12*w i=rateF F i*(∑ j, w j)) (hi : i ∈ F) :
    ∃ j ∉ bank x a u, paysHit x C F i j := by
  obtain ⟨j,hj,e,t⟩ := weakSolo g di l hu p s b z hi
  rw [Dsymm] at e
  refine ⟨j,hj,e,t,?_⟩
  have l := halfLine g hu p s z (.inr hj)
  rw [← add_sum_erase _ _ (s hi),show rateF F i=1 by simp [rateF,hi],gapAt18 e] at l
  by_contra! h
  have even (k : I) (hk : k ∈ C.erase i) : 2 ∣ rateF F k*gap x j k := by
    by_cases a : k ∈ F
    · have b := h k (s a)
      have c : D x j k≠18 := fun r => ne_of_mem_erase hk (t k a r)
      have n : j≠k := by rintro rfl;exact hj (p.sub (s a))
      have l : D x j k=12 ∨ D x j k=16 := by rcases shortLengths g short j k with v|v|v|v|v <;> tauto
      rw [rateF,ite_eq_left a,one_mul,gap,ite_eq_right n]
      rcases l with v|v <;> rw [v] <;> decide
    rw [rateF,ite_eq_right a];exact dvd_mul_right _ _
  have := dvd_sum even;omega


def exit14 (x : Code 54) (a : J) (u : ℤ) (i : I) := ∑ j ∈ (bank x a u)ᶜ, E x 14 i j
lemma exitPos (x : Code 54) (a : J) (u : ℤ) (i : I) : 0 ≤ exit14 x a u i ∧ exit14 x a u i ≤ deg x 14 i :=
  ⟨sum_nonneg fun _ _ => eNonneg _ _ _ _,sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => eNonneg _ _ _ _⟩
lemma exitPaid {T : Finset I} (s : T ⊆ F) (h : ∀ i ∈ T, ∃ j ∉ bank x a u, paysHit x C F i j) :
    (T.card:ℤ) ≤ ∑ v ∈ C, exit14 x a u v := by
  classical
  choose! y out t using h
  have inj : Set.InjOn y T := by
    intro i hi j hj e
    have p := (t i hi).1;rw [e] at p;exact (t j hj).2.1 i (s hi) p
  have r (j : I) (hj : j ∈ T.image y) : 1 ≤ ∑ v ∈ C, E x 14 j v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨v,hv,e⟩ := (t i hi).2.2
    have b := single_le_sum (f:=E x 14 (y i)) (fun k _ => eNonneg x 14 (y i) k) hv
    rwa [show E x 14 (y i) v=1 by simp [E,e]] at b
  have b := sum_le_sum r;rw [sum_const,nsmul_eq_mul,mul_one,card_image_of_injOn inj,sum_comm] at b
  apply b.trans;apply sum_le_sum;intro v _
  rw [sum_congr rfl (fun j _ => Esymm x 14 j v)]
  have sub : T.image y ⊆ (bank x a u)ᶜ := by
    intro j hj;obtain ⟨i,hi,rfl⟩ := mem_image.mp hj;exact mem_compl.mpr (out i hi)
  exact sum_le_sum_of_subset_of_nonneg sub fun j _ _ => eNonneg x 14 v j


end A25.EvenCase
