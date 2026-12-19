import LeapsInBounds.Proofs.A25.HexCut4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


theorem fiveTips20 (g : Good x) (e : D x i j=20) : deg x 18 i+deg x 18 j ≤ 5 := by
  by_contra! bad
  have d : deg x 18 i+deg x 18 j=6 := by have := edge20 g e;omega
  let T := hex x i j
  obtain ⟨n,a,b⟩ := hexEnds e
  have ni : i ∉ insert j (both x i j 18) := by simp [a,n]
  have m : ((Tᶜ).card:ℤ)=46 := by
    rw [card_compl,Fintype.card_fin];unfold T hex;rw [card_insert_of_notMem ni,card_insert_of_notMem b]
    have := cardBoth x i j e.ge 18 (by decide);omega
  have l := hexExits g e d
  have y := sum_le_sum (s:=Tᶜ) fun v hv => hexToken g e d v (mem_compl.mp hv)
  simp only [sum_const,nsmul_eq_mul,m,sum_add_distrib] at y
  have f : 22 ≤ ∑ k ∈ T, deg x 14 k := by
    have t := cutDegree x T 14
    have z := sum_nonneg (s:=T) fun v _ => sum_nonneg (s:=T) fun k _ => eNonneg x 14 v k
    unfold T at *;linarith only [l,y,t,z]
  have u : 18 ≤ ∑ k ∈ T, score x k := by
    have c (k : I) (hk : k ∈ both x i j 18) : deg x 14 k ≤ score x k := by
      rw [solo x (hexShort g e d k hk)];have := defPos4 g k;omega
    unfold T hex at f ⊢;rw [sum_insert ni,sum_insert b] at f ⊢
    have := sum_le_sum c;have := (isoInfo g e.ge).1 e
    have := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,e])).1 (by rw [Dsymm,e]);omega
  have keep (v : I) (hv : v ∈ T) : mate x v ∈ T := by
    simp only [T,hex,mem_insert] at hv ⊢
    rcases hv with rfl|rfl|h
    · exact Or.inr (.inl (matchEq g e.ge))
    · exact Or.inl (matchEq g (by rw [Dsymm,e]))
    rcases matchCases x v with ⟨w,_⟩|w
    · rw [w];exact .inr (.inr h)
    exact False.elim ((hexShort g e d v h _) |>.not_ge w)
  let z (v : I) := ∑ k ∈ T, E x 18 v k
  have nn (v : I) : 0 ≤ z v := sum_nonneg fun k _ => eNonneg x 18 v k
  have hit (v : I) (hv : v ∉ T) (r : leanRoot x v) : 1 ≤ z v := by
    have t := hexToken g e d v hv;rw [sum_add_distrib] at t
    have h := sum_le_sum_of_subset_of_nonneg (f:=E x 14 v) (subset_univ T) fun k _ _ => eNonneg x 14 v k
    change _ ≤ deg x 14 v at h;rw [r.2.1] at h;unfold z T at *;linarith only [h,t]
  have t := closedCut g T keep z nn hit
  change (∑ v ∈ Tᶜ, z v) ≤ 24 at l
  by_cases s : 15 ≤ S x
  · linarith only [t 1 (.inr ⟨rfl,s⟩),m,l,u,(scoreFloor g).1]
  linarith only [t 2 (.inl rfl),m,l,u,s]

end A25.EvenCase