import LeapsInBounds.Proofs.A25.LocalCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma more20 (g : Good x) (n : N x 20=4) (e : D x i j=20) : ∃ k l, k≠i ∧ k≠j ∧ D x k l=20 := by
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
  have st := h.trans t
  have := deg_nn x 22 i;have := deg_nn x 24 i;have := deg_nn x 22 j;have := deg_nn x 24 j;omega

structure Duo (x : Code 54) (i j k l : I) : Prop where
  e : D x i j=20
  f : D x k l=20
  ki : k≠i
  kj : k≠j
  li : l≠i
  lj : l≠j

lemma Duo.rev (h : Duo x i j k l) : Duo x k l i j :=
  ⟨h.f,h.e,h.ki.symm,h.li.symm,h.kj.symm,h.lj.symm⟩

lemma topCounts (g : Good x) (n : 256 ≤ N x 18) :
    N x 20=4 ∧ N x 22=0 ∧ 3*(270-N x 18)+N x 14=S x+32 := by
  have := (flatTotals g).1;have := twoFarPairs g;have := scoreNoLast g
  have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i);omega

lemma getDuo (g : Good x) (n : 256 ≤ N x 18) : ∃ i j k l, Duo x i j k l := by
  obtain ⟨i,j,e⟩ := middleEdge g
  have t := topCounts g n
  have y : D x i j=20 := by
    rcases e with e|e
    · exact e
    have := farCount x i j (by omega);rw [e] at this;omega
  obtain ⟨k,l,p,q,z⟩ := more20 g t.1 y
  refine ⟨i,j,k,l,y,z,p,q,?_,?_⟩
  · rintro rfl
    have m := matchEq g y.ge;have u := matchEq g (i:=l) (j:=k) (by rw [Dsymm,z]);exact q (u.symm.trans m)
  rintro rfl
  have m := matchEq g (i:=l) (j:=i) (by rw [Dsymm,y]);have u := matchEq g (i:=l) (j:=k) (by rw [Dsymm,z]);exact p (u.symm.trans m)

def quad (i j k l : I) : Finset I := {i,j,k,l}
lemma Duo.sum4 (h : Duo x i j k l) (f : I → ℤ) :
    ∑ v ∈ quad i j k l, f v=f i+f j+(f k+f l) := by
  have ij : i≠j := by rintro rfl;have := h.e;rw [Dself] at this;omega
  have kl : k≠l := by rintro rfl;have := h.f;rw [Dself] at this;omega
  unfold quad;rw [sum_insert (by simp [ij,h.ki.symm,h.li.symm]),sum_insert (by simp [h.kj.symm,h.lj.symm]),sum_pair kl,add_assoc]

def spare (x : Code 54) (i j k l : I) := ∑ v ∈ (quad i j k l)ᶜ, blindMass x v
lemma duoMass (g : Good x) (h : Duo x i j k l) :
    let V := 250-N x 18+deg x 18 i+deg x 18 j+(deg x 18 k+deg x 18 l)
    let R := ∑ v, residualD x v
    let Y := spare x i j k l
    0 ≤ R ∧ R ≤ V ∧ 2*(∑ v, tired x v) ≤ 8+V+R ∧
      (V-R≤3 → Y≤V) ∧ (V-R≤4 → 4*(Y-R)≤7*(V-R)) := by
  have a := farTired g h.e.ge;have b := farTired g (i:=j) (j:=i) (by rw [Dsymm,h.e])
  have c := farTired g h.f.ge;have d := farTired g (i:=l) (j:=k) (by rw [Dsymm,h.f])
  let U := quad i j k l
  have z : (∑ v ∈ Uᶜ, residualD x v)=∑ v, residualD x v := by
    have s := sum_add_sum_compl U (residualD x);rw [h.sum4,a.1,b.1,c.1,d.1] at s;simpa using s
  have v : (∑ v ∈ Uᶜ, deficit x v)=250-N x 18+deg x 18 i+deg x 18 j+(deg x 18 k+deg x 18 l) := by
    have s := sum_add_sum_compl U (deficit x);rw [h.sum4,deficitSum4] at s;unfold deficit at *;omega
  have t := sum_add_sum_compl U (tired x);rw [h.sum4,a.2,b.2,c.2,d.2] at t
  have p := sum_le_sum (s:=Uᶜ) fun v _ => show 2*tired x v ≤ deficit x v+residualD x v by
    have := cap18 g v;unfold tired deficit residualD;split_ifs <;> omega
  rw [← mul_sum,sum_add_distrib,z,v] at p
  have y := blindStore g Uᶜ;dsimp only at y;rw [z,v] at y
  dsimp only;refine ⟨sum_nonneg fun v _ => residualNN x v,by omega,by omega,?_,y.2.2.2.2⟩
  intro r;have o := y.2.2.2.1 r;unfold U at o;unfold spare;omega

end A25.EvenCase
