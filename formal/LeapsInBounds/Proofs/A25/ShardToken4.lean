import LeapsInBounds.Proofs.A25.TwinSix4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

lemma uniformLine (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : lightBank x a u)
    (m : C.card=6) (i : I) : ∑ j ∈ C, gap x i j=if i ∈ C then 6 else if i ∈ bank x a u then 0 else 3 := by
  have eq := (shardSix g hu p l).2 m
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
lemma smallBankLine (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : lightBank x a u)
    (m : C.card=6) (hi : i ∈ C) : ∑ j ∈ bank x a u, gap x i j=6 := by
  rw [← sum_subset p.sub (f:=gap x i) (fun j hj n => by rw [gapRev];exact shardWall g hu p hj n hi),uniformLine g hu p l m,ite_eq_left hi]

lemma tokenSum (g : Good x) (L : Finset I) (i : I) (c : ∑ j ∈ L, gap x i j=3) :
    1 ≤ ∑ j ∈ L, (E x 18 i j+E x 14 i j) := by
  have r (j : I) (hj : j ∈ L) : gap x i j=3*E x 18 i j+2*E x 16 i j+E x 14 i j := by
    have q := single_le_sum (f:=gap x i) (fun k _ => gapNN g i k) hj
    by_cases n : i=j
    · subst j;norm_num [Dself,E,gap]
    have h := lengths g i j n
    have e : D x i j=12 ∨ D x i j=14 ∨ D x i j=16 ∨ D x i j=18 := by unfold gap at q c;rw [ite_eq_right n] at q;omega
    rcases e with t|t|t|t <;> norm_num [E,t,gap,n]
  rw [sum_congr rfl r,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at c
  have := sum_nonneg (s:=L) fun j _ => eNonneg x 18 i j
  have := sum_nonneg (s:=L) fun j _ => eNonneg x 14 i j
  rw [sum_add_distrib];omega

lemma sideToken (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (l : lightBank x a u)
    (m : C.card=6) (b : (bank x a u).card=28) :
    26 ≤ ∑ i ∈ C, ∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j) := by
  have r (i : I) (hi : i ∈ (bank x a u)ᶜ) : 1 ≤ ∑ j ∈ C, (E x 18 i j+E x 14 i j) := by
    have h := mem_compl.mp hi
    apply tokenSum g;rw [uniformLine g hu p l m,ite_eq_right h,ite_eq_right (show i∉C from fun e => h (p.sub e))]
  have w := sum_le_sum r
  rw [sum_const,nsmul_eq_mul,card_compl,b,Fintype.card_fin,sum_comm] at w
  norm_num at w
  exact w.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Esymm x 18 j i,Esymm x 14 j i])

end A25.EvenCase
