import LeapsInBounds.Proofs.A25.ShieldCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma after20 (g : Good x) (n : 4 ≤ N x 20) (e : D x i j=20) : ∃ k l, k≠i ∧ k≠j ∧ D x k l=20 := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  by_contra! bad
  have h := sum_add_sum_compl ({i,j} : Finset I) (deg x 20)
  have p (v : I) (hv : v ∈ ({i,j} : Finset I)ᶜ) : deg x 20 v=0 := by
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hv
    exact sum_eq_zero fun w _ => ite_eq_right (bad v w hv.1 hv.2)
  rw [sum_eq_zero p,sum_pair ne] at h
  have t := n;unfold N at t
  have ai := (farIso g e.ge).1;have aj := (farIso g f.ge).1
  have st := t.trans h.ge
  have := deg_nn x 22 i;have := deg_nn x 24 i;have := deg_nn x 22 j;have := deg_nn x 24 j;omega

lemma afterDuo (g : Good x) (n : 6 ≤ N x 20) (h : Duo x i j k l) :
    ∃ v ∉ quad i j k l, 20 ≤ D x v (mate x v) := by
  by_contra! bad
  have z (v : I) (hv : v ∈ (quad i j k l)ᶜ) : deg x 20 v=0 := by
    rcases matchCases x v with ⟨m,w⟩|e
    · exact (slackSolo w m).2.1
    exact (not_lt.mpr e (bad v (mem_compl.mp hv))).elim
  have y : (∑ v ∈ quad i j k l, deg x 20 v)+(∑ v ∈ (quad i j k l)ᶜ, deg x 20 v)=N x 20 := sum_add_sum_compl _ _
  rw [sum_eq_zero z,h.sum4,(slack20 g h.e).2.1,(slack20 g h.f).2.1,
    (slack20 g (i:=j) (j:=i) (by rw [Dsymm,h.e])).2.1,(slack20 g (i:=l) (j:=k) (by rw [Dsymm,h.f])).2.1] at y
  omega
lemma extendDuo (g : Good x) (n : 4 ≤ N x 20) (e : D x i j=20) : ∃ k l, Duo x i j k l := by
  obtain ⟨k,l,p,q,z⟩ := after20 g n e
  refine ⟨k,l,e,z,p,q,?_,?_⟩
  · rintro rfl
    have m := matchEq g e.ge;have u := matchEq g (i:=l) (j:=k) (by rw [Dsymm,z]);exact q (u.symm.trans m)
  rintro rfl
  have m := matchEq g (i:=l) (j:=i) (by rw [Dsymm,e]);have u := matchEq g (i:=l) (j:=k) (by rw [Dsymm,z]);exact p (u.symm.trans m)

lemma twoTiredOut (g : Good x) {v w : I} (h : 20 ≤ D x i j) (e : 20 ≤ D x v w)
    (n : i≠v) (hi : i ∉ C) (hv : v ∉ C) : 2+(∑ r ∈ C, tired x r) ≤ ∑ r, tired x r := by
  have t := tiredOut g h (C:=insert v C) (by simp [n,hi]);rw [sum_insert hv,(farTired g e).2] at t;omega

lemma shieldTriple (g : Good x) (s : Slack x ≤ 2) (n : 6 ≤ N x 20)
    (t : 16+Slack x+3*N x 22 < 2*parityCount x) :
    34 ≤ N x 14+(∑ v, residualD x v) ∨ 60 ≤ N x 14+4*(∑ v, tired x v) := by
  obtain ⟨i,j,e,d⟩ := hasFive g (by omega)
  obtain ⟨k,l,h⟩ := extendDuo g (by omega) e
  obtain ⟨v,hv,f⟩ := afterDuo g n h
  simp only [quad,mem_insert,mem_singleton,not_or] at hv
  let Q := same x k l ∩ same x k v
  have cq : (Q.card:ℤ) ≤ 3 := by
    have := same_meet x k l v;have := h.f;have := g k v (Ne.symm hv.2.2.1);have := g l v (Ne.symm hv.2.2.2);unfold Q;omega
  have u0 : ((same x i j ∪ Q).card:ℤ) ≤ 8 := by
    have := card_union_le (same x i j) Q;have := same_size x i j;omega
  obtain ⟨a,u,hu,b,m,w,_⟩ := shieldPick g s (same x i j ∪ Q) (by omega)
  have r : x i a ≠ x j a := fun y => w (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,y⟩))
  rcases markedCross g e.ge (fivePrice g e d) hu m b r with z|z
  · exact .inl z
  right;by_contra! bad
  have force {p q : I} (o : 20 ≤ D x p q) (pi : p≠i) (pj : p≠j) : p ∈ bank x a u := by
    by_contra y
    by_cases a0 : i ∈ bank x a u
    · have := twoTiredOut g o (show 20 ≤ D x j i by rw [Dsymm,e]) pj y (fun j0 => r (sameSide a0 j0));omega
    have := twoTiredOut g o e.ge pi y a0;omega
  have k0 := force h.f.ge h.ki h.kj
  have l0 := force (show 20 ≤ D x l k by rw [Dsymm,h.f]) h.li h.lj
  have v0 := force f hv.1 hv.2.1
  exact w (mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sameSide k0 l0⟩,
    mem_filter.mpr ⟨mem_univ _,sameSide k0 v0⟩⟩))

end A25.EvenCase