import LeapsInBounds.Proofs.A25.Cash4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma cashFour (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (m : C.card=4) :
    32 ≤ ∑ i ∈ C, cash x i a := by
  have t (i : I) (hi : i ∈ C) : 8 ≤ cash x i a := by
    apply cashBlock g hu p hi
    intro j hj
    have n : j≠i := by rintro rfl;exact hj (p.sub hi)
    have r := single_le_sum (f:=gap x j) (fun k _ => gapNN g j k) hi
    rw [fourLine g hu p m,ite_eq_right (show j∉C from fun z => hj (p.sub z)),ite_eq_right hj,gap,ite_eq_right n] at r
    rw [Dsymm];omega
  have r := sum_le_sum t;rw [sum_const,nsmul_eq_mul,m] at r;exact r

lemma cashHeavy (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (hi : i ∈ C) (h : ∑ j, w j < 6*w i) : 8 ≤ cash x i a := by
  have t (j : I) (e : j ∉ bank x a u) : D x i j < 18 := by
    by_contra! z
    have l := single_le_sum (f:=fun v => w v*gap x j v) (fun v _ => mul_nonneg (p.nn _) (gapNN g j v)) (mem_univ i)
    have q := shardOuter g hu p e
    have r : 3 ≤ gap x j i := by
      have n : j≠i := by intro y;subst j;rw [Dself] at z;omega
      rw [gapRev];unfold gap;rw [ite_eq_right n.symm];omega
    have := mul_le_mul_of_nonneg_left r (p.nn i);omega
  exact cashBlock g hu p hi t

lemma cashCap (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j) (m : C.card=6) (b : (bank x a u).card=28) :
    16 ≤ ∑ i ∈ C, cash x i a := by
  have k := capClosed g hu p l m
  have h (i : I) (hi : i ∈ C) : 2*(outTokens x a u i+outTokens x a u (mate x i)) ≤ 12+(cash x i a+cash x (mate x i) a) := by
    rcases matchCases x i with ⟨r,z⟩|e
    · have := cashTicket g z (p.sub hi) (capInner g hu p l m hi)
      rw [r];omega
    rw [cashFar g e,cashFar g (show 20 ≤ D x (mate x i) i by rw [Dsymm];exact e)]
    obtain ⟨f,q⟩ := tariffClosed g e (p.sub hi) (p.sub (k i hi))
    rw [f,q];have := outLimit x a u i;have := outLimit x a u (mate x i);unfold fare;omega
  have y := sum_le_sum h
  rw [← mul_sum,closedSum g k,sum_add_distrib,sum_const,nsmul_eq_mul,m,closedSum g k (fun i => cash x i a)] at y
  have v : ((54-(bank x a u).card : ℕ):ℤ) ≤ ∑ i ∈ C, outTokens x a u i := capToken g hu p l m
  omega

lemma cashSpoke (g : Good x) (hu : u=1 ∨ u= -1) (p : Spoke x a u i F)
    (b : (bank x a u).card ≤ 28) : 24 ≤ ∑ k ∈ insert i F, cash x k a := by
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
  have k (j : I) (hj : j ∈ F) : 2*deg x 14 j ≤ cash x j a := by
    have := cashMin (spokeSolo g hu p j (mem_insert_of_mem hj)) a;have := blindNN x j a;omega
  have q := sum_le_sum k;rw [← mul_sum] at q
  have e (v : I) (n : v ∉ bank x a u) : D x i v < 18 := by
    have t := spokeLine g hu p v
    have ne : i≠v := by rintro rfl;exact n p.here
    rw [ite_eq_right (Ne.symm ne),ite_eq_right (show v∉F from fun z => n (p.side z)),ite_eq_right n,gapRev x v i,gap,ite_eq_right ne] at t
    have := sum_nonneg (s:=F) fun j _ => gapNN g v j;omega
  have := blindTip p.here e;have := deg_nn x 14 i
  have := cashMin (spokeSolo g hu p i (mem_insert_self _ _)) a
  rw [sum_insert p.n];omega

end A25.EvenCase
