import LeapsInBounds.Proofs.A25.LoadPair4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma burdenArith (a b c d e f h k : ℤ)
    (n : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 3 ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (l : (1 ≤ a → c ≤ 10) ∧ (2 ≤ a → c ≤ 6) ∧ (3 ≤ a → c ≤ 3))
    (r : (1 ≤ b → d ≤ 10) ∧ (2 ≤ b → d ≤ 6) ∧ (3 ≤ b → d ≤ 3))
    (p : a+b=4 → c+d ≤ 8) (q : a+b=5 → c+d ≤ 3) (t : 6 ≤ a+b → c+d ≤ 0)
    (u : h=62-4*(e+2*c+3*a)) (v : k=62-4*(f+2*d+3*b)) (hh : -46 ≤ h) (kk : -46 ≤ k)
    (z : 0 ≤ 14-3*(a+b)+e+f) :
    3*((if a=0 then max 0 (-6-h) else 2*max 0 (-6-h))+(if b=0 then max 0 (-6-k) else 2*max 0 (-6-k))) ≤
    40*(14-3*(a+b)+e+f) := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega
lemma burdenPair (g : Good x) (i : I) :
    3*(burden x i+burden x (mate x i)) ≤ 40*(score x i+score x (mate x i)) := by
  have z := noDebt g i
  rcases matchCases x i with ⟨r,p⟩|u
  · rw [r];have := soloToll g i p;omega
  generalize hx : mate x i=j at *
  have n : i≠j := by rintro rfl; rw [Dself] at u;omega
  have a := isoInfo g u;have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact u);rw [Dsymm x j i] at b
  have := deg_nn x 14 i;have := deg_nn x 14 j;have := deg_nn x 16 i;have := deg_nn x 16 j
  have := deg_nn x 18 i;have := deg_nn x 18 j;have h := (hFloor g i).1;have k := (hFloor g j).1
  unfold burden
  rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with y|y|y
  · obtain ⟨l,r⟩ := biasedFar g y
    obtain ⟨w,t⟩ := biasedFar g (i:=j) (j:=i) (by rw [Dsymm,y])
    obtain ⟨si,hi⟩ := a.1 y;obtain ⟨sj,hj⟩ := b.1 y
    rw [show score x i+score x j=14-3*(deg x 18 i+deg x 18 j)+deg x 14 i+deg x 14 j by omega]
    exact burdenArith _ _ _ _ _ _ _ _ (by omega) r t (fourAt20 g y) (sharp20 g y) (edge20 g y).2.1 hi hj h k (by omega)
  · have p := a.2.1 y;have q := b.2.1 y;rw [p.2,q.2,ite_eq_left rfl,ite_eq_left rfl]
    have := edge22 g y;have := cost22 g y
    have l (v w : I) (e : D x v w=22) : H x v=58-4*deg x 14 v-8*deg x 16 v := by
      have := rowH g v;have := farIso g (show 20 ≤ D x v w by omega);have t := degHere x v w;rw [e] at t
      have := deg_nn x 20 v;have := deg_nn x 24 v;omega
    have := l i j y;have := l j i (by rw [Dsymm,y]);omega
  have p := a.2.2 y;have q := b.2.2 y;rw [p.2.1,q.2.1,ite_eq_left rfl,ite_eq_left rfl]
  have l := pairProjection x i j 6;rw [y] at l;have := (debtLower g).2.1;omega

theorem burdenTotal (g : Good x) : 3*(∑ i, burden x i) ≤ 40*S x := by
  have t := sum_le_sum (s:=univ) (fun i _ => burdenPair g i)
  rw [← mul_sum,← mul_sum,pairSum g,pairSum g] at t;unfold S;unfold I at *;omega

end A25.EvenCase