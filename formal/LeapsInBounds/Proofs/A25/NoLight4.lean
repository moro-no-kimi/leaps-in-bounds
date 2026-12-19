import LeapsInBounds.Proofs.A25.DimCover4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}

lemma outward (d : deg x 18 i=4) (hu : u=1 ∨ u= -1) (n : i ∉ bank x a u)
    (t : ∀ j, D x i j=18 → j ∈ bank x a u) : opposite4 x i a=1 := by
  have e (j : I) (hj : j ∈ shell x i 18) : X x j a=u := onBank.mp (t j (mem_filter.mp hj).2)
  have v : X x i a= -u := by rw [onBank] at n;have := Xpm x i a;omega
  unfold opposite4 Y vec;rw [sum_congr rfl e,sum_const,nsmul_eq_mul,shell_card,d,v,show 4*u= -4*(-u) by ring,ite_eq_left rfl]

theorem noLight (g : Good x) (short : ∀ i j, D x i j<20) (hu : u=1 ∨ u= -1)
    (m : 28 ≤ (bank x a u).card) : ¬ lightBank x a u := by
  intro l
  obtain ⟨s,q,h⟩ := lightPrice g short hu l m
  have d (i : I) : 2 ≤ deg x 18 i := by by_cases z : deg x 18 i=5;omega;have := (h i z).2.1;omega
  obtain ⟨i,hi⟩ : ∃ i, deg x 18 i≠5 := by
    by_contra! n;have t := deficitSum4 x;simp [deficit,n] at t;omega
  have y (b : J) (v : ℤ) (hv : v=1 ∨ v= -1) (e : 28 ≤ (bank x b v).card) (t : lightBank x b v) :
      1 ≤ opposite4 x i b := by
    obtain ⟨n,r,k⟩ := (lightPrice g short hv t e).2.2 i hi
    exact le_of_eq (outward r hv n k).symm
  have b := dimCover g d (opposite4 x i) (fun _ => by unfold opposite4;split <;> decide) y
  have := oppositeCount g (h i hi).2.1
  have := (topCuspGrid g (by omega)).1;omega

lemma shortDim (g : Good x) (short : ∀ i j, D x i j<20) (d : ∀ i, 2 ≤ deg x 18 i) :
    parityCount x ≤ 270-N x 18 := by
  simpa using dimCover g d (fun _ => 0) (fun _ => le_refl _) (fun _ _ hu m l => (noLight g short hu m l).elim)

end A25.EvenCase
