import LeapsInBounds.Proofs.A25.Toll4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k u v : Fin m} {a : J}

lemma tipInner (g : Good x) (p : deg x 18 i = 5) (q : deg x 18 j = 5) (r : deg x 18 k = 5)
    (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16)
    (hu : u ∈ tips x i j k) (hv : v ∈ tips x i j k) : D x u v ≠ 18 := by
  by_cases n : u=v
  · subst v; rw [Dself]; decide
  have a := (triangleProjection g p q r e f h).1
  have b := (triangleProjection g p r q f e (by rw [Dsymm,h])).1
  have c := (triangleProjection g q r p h (by rw [Dsymm,e]) (by rw [Dsymm,f])).1
  have y {l : Fin m} (t : deg x 18 l = 5) (z : u ∈ shell x l 18) (w : v ∈ shell x l 18) :=
    starClean g l t u v (mem_filter.mp z).2 (mem_filter.mp w).2 n
  simp only [tips,mem_union] at hu hv
  have d : D x u v = 12 := by
    rcases hu with (z|z)|z <;> rcases hv with (w|w)|w <;>
      first | exact y p z w | exact y q z w | exact y r z w | exact a u z v w | exact b u z v w | exact c u z v w |
        (rw [Dsymm]; first | exact a v w u z | exact b v w u z | exact c v w u z)
  omega
lemma tipCenter (x : Code m) (e : D x i j = 16) (f : D x i k = 16) (h : D x j k = 16)
    (hu : u ∈ tips x i j k) : E x 18 u i + E x 18 u j + E x 18 u k = 1 := by
  have := perimeter x i j u; have := perimeter x i k u; have := perimeter x j k u
  simp only [tips,mem_union,shell,mem_filter] at hu
  unfold E; rw [Dsymm x u i,Dsymm x u j,Dsymm x u k]; split_ifs <;> omega

def matchSign (x : Code m) (i : Fin m) (a : J) (v : Fin m) : ℤ := if X x v a = X x i a then 1 else 0
lemma brightDeg (g : Good x) (i : Fin m) (a : J) (u : Fin m) (one : 1 ≤ ∑ v, E x 18 u v * matchSign x i a v) :
    2-X x i a*X x u a ≤ (∑ v, E x 18 u v * matchSign x i a v)+2*(5-deg x 18 u) := by
  have e : 2*(∑ v, E x 18 u v * matchSign x i a v) = deg x 18 u + X x i a * Y x u a := by
    simp only [E,Y,vec,shell,sum_filter,deg,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro v _
    unfold matchSign; rcases Xpm x i a with b|b <;> rcases Xpm x v a with c|c <;> rw [b,c] <;> split_ifs <;> first | decide | contradiction
  have l : 0 ≤ ∑ v, E x 18 u v * matchSign x i a v := by
    apply sum_nonneg; intro v _; unfold E matchSign; split_ifs <;> decide
  by_cases t : deg x 18 u = 5
  · have h := sat18 g t a; rcases Xpm x i a with b|b <;> rw [b] at e ⊢ <;> have := Xpm x u a <;> omega
  have := cap18 g u; rcases Xpm x i a with b|b <;> rcases Xpm x u a with c|c <;> rw [b,c] <;> omega

end A25.EvenCase
