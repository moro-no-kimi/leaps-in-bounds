import LeapsInBounds.Proofs.A25.BlockBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u W : ℤ} {C F : Finset I} {w f : I → ℤ}
lemma capEqual (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) :
    6 ≤ C.card ∧ (C.card=6 → ∀ i ∈ C, 6*w i=∑ j, w j) := by
  have h := sum_le_sum (s:=C) fun i h => l i h
  rw [← mul_sum,shardSum p,sum_const,nsmul_eq_mul] at h
  have lim : 6 ≤ C.card := by exact_mod_cast (le_of_mul_le_mul_right h p.mass)
  refine ⟨lim,?_⟩;intro r i hi
  have y := single_le_sum (f:=fun j => (∑ k, w k)-6*w j) (fun j h => sub_nonneg.mpr (l j h)) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,shardSum p,r] at y;have := l i hi;omega

lemma capLine (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j)
    (m : C.card=6) (i : I) : ∑ j ∈ C, gap x i j=if i ∈ C then 6 else if i ∈ bank x a u then 0 else 3 := by
  have eq := (capEqual p l).2 m
  let W := ∑ j, w j
  have q : W*(∑ j ∈ C, gap x i j)=6*(∑ j, w j*gap x i j) := by
    rw [← sum_subset (f:=fun j => w j*gap x i j) (subset_univ C) (fun j _ hj => by rw [p.off hj,zero_mul]),mul_sum,mul_sum]
    apply sum_congr rfl;intro j hj;rw [← mul_assoc,eq j hj]
  apply mul_left_cancel₀ (show W≠0 from ne_of_gt p.mass)
  rw [q];split
  · rename_i hi;rw [shardInner g hu p (p.sub hi),eq i hi];unfold W;ring
  rename_i n;split
  · rename_i h;rw [shardInner g hu p h,p.off n];ring
  rename_i h;unfold W;linarith only [shardOuter g hu p h]
lemma capInner (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j)
    (m : C.card=6) (hi : i ∈ C) : ∑ j ∈ bank x a u, gap x i j=6 := by
  rw [← sum_subset p.sub (f:=gap x i) (fun j hj n => by rw [gapRev];exact shardWall g hu p hj n hi),capLine g hu p l m,ite_eq_left hi]

lemma capToken (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j)
    (m : C.card=6)  :
    ((54-(bank x a u).card : ℕ):ℤ) ≤ ∑ i ∈ C, ∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j) := by
  have r (i : I) (hi : i ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ C, (E x 18 i j+E x 14 i j) := by
    have h := mem_compl.mp hi
    apply tokenSum g;rw [capLine g hu p l m,ite_eq_right h,ite_eq_right (show i∉C from fun e => h (p.sub e))]
  have w := sum_le_sum r
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at w
  norm_num at w
  exact w.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Esymm x 18 j i,Esymm x 14 j i])

lemma oneTicket (g : Good x) (short : ∀ j, D x i j < 20) (hi : i ∈ bank x a u)
    (q : ∑ j ∈ bank x a u, gap x i j=6) :
    (∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j)) ≤ 3+deg x 14 i+deficit x i ∧
    2*(∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j)) ≤ 7+deg x 14 i+deficit x i+(∑ j ∈ (bank x a u)ᶜ, E x 14 i j) := by
  have e (j : I) : gap x i j=3*E x 18 i j+2*E x 16 i j+E x 14 i j := by
    by_cases n : i=j
    · subst j;norm_num [Dself,E,gap]
    have := lengths g i j n;have := short j
    rcases (show D x i j=12 ∨ D x i j=14 ∨ D x i j=16 ∨ D x i j=18 by omega) with t|t|t|t <;> norm_num [E,t,gap,n]
  simp only [e,sum_add_distrib,← mul_sum] at q
  have t (k : ℤ) : (∑ j ∈ bank x a u, E x k i j)+(∑ j ∈ (bank x a u)ᶜ, E x k i j)=deg x k i := sum_add_sum_compl _ _
  have := t 18;have := t 14;have := cap18 g i
  have := sum_nonneg (s:=bank x a u) fun j _ => eNonneg x 18 i j
  have := sum_nonneg (s:=bank x a u) fun j _ => eNonneg x 14 i j
  have := outerTips g hi;unfold deficit;rw [sum_add_distrib];constructor <;> omega


end A25.EvenCase
