import LeapsInBounds.Proofs.A25.ShardToken4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

lemma ticket (g : Good x) (short : ∀ i j, D x i j < 20) (hi : i ∈ bank x a u)
    (q : ∑ j ∈ bank x a u, gap x i j=6) :
    (∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j)) ≤ 3+deg x 14 i+deficit x i ∧
    2*(∑ j ∈ (bank x a u)ᶜ, (E x 18 i j+E x 14 i j)) ≤ 7+deg x 14 i+deficit x i+(∑ j ∈ (bank x a u)ᶜ, E x 14 i j) := by
  have e (j : I) : gap x i j=3*E x 18 i j+2*E x 16 i j+E x 14 i j := by
    by_cases n : i=j
    · subst j;norm_num [Dself,E,gap]
    have := lengths g i j n;have := short i j
    rcases (show D x i j=12 ∨ D x i j=14 ∨ D x i j=16 ∨ D x i j=18 by omega) with t|t|t|t <;> norm_num [E,t,gap,n]
  simp only [e,sum_add_distrib,← mul_sum] at q
  have t (k : ℤ) : (∑ j ∈ bank x a u, E x k i j)+(∑ j ∈ (bank x a u)ᶜ, E x k i j)=deg x k i := sum_add_sum_compl _ _
  have := t 18;have := t 14;have := cap18 g i
  have := sum_nonneg (s:=bank x a u) fun j _ => eNonneg x 18 i j
  have := sum_nonneg (s:=bank x a u) fun j _ => eNonneg x 14 i j
  have := outerTips g hi;unfold deficit;rw [sum_add_distrib];constructor <;> omega

def ticketBill (x : Code 54) (a : J) (u : ℤ) (i : I) :=
    deg x 14 i+deficit x i+(∑ j ∈ (bank x a u)ᶜ, E x 14 i j)
lemma shardBill (g : Good x) (short : ∀ i j, D x i j < 20) (hu : u=1 ∨ u= -1)
    (p : shard x a u C w) (l : lightBank x a u) (m : C.card=6) (b : (bank x a u).card=28) :
    8 ≤ ∑ i ∈ C, (deg x 14 i+deficit x i) ∧ 10 ≤ ∑ i ∈ C, ticketBill x a u i := by
  have h := sideToken g hu p l m b
  have d := sum_le_sum (s:=C) fun i hi => (ticket g short (p.sub hi) (smallBankLine g hu p l m hi)).1
  have e := sum_le_sum (s:=C) fun i hi => (ticket g short (p.sub hi) (smallBankLine g hu p l m hi)).2
  rw [← mul_sum] at e
  unfold ticketBill;simp only [sum_add_distrib,sum_const,nsmul_eq_mul,m] at d e h ⊢
  constructor <;> omega
lemma onTwin (g : Good x) (short : ∀ i j, D x i j < 20) (hu : u=1 ∨ u= -1)
    (l : lightBank x a u) (m : 28 ≤ (bank x a u).card) :
    16 ≤ ∑ i ∈ bank x a u, (deg x 14 i+deficit x i) ∧ 20 ≤ N x 14+(270-N x 18) := by
  obtain ⟨C,B,w,v,p,q,c,b,d⟩ := twinSix g hu l m
  have y := le_antisymm (bank28 g hu l) m
  have r := shardBill g short hu p l c y;have t := shardBill g short hu q l b y
  have nn (i : I) : 0 ≤ deg x 14 i+deficit x i := by unfold deficit;have := deg_nn x 14 i;have := cap18 g i;omega
  have su := union_subset p.sub q.sub
  have h := sum_le_sum_of_subset_of_nonneg su fun i _ _ => nn i
  have e := sum_le_sum_of_subset_of_nonneg (f:=ticketBill x a u) su fun i _ _ =>
    add_nonneg (nn i) (sum_nonneg fun j _ => eNonneg x 14 i j)
  rw [sum_union d] at h e
  refine ⟨by omega,?_⟩
  have z (j : I) (_ : j ∈ (bank x a u)ᶜ) : (∑ i ∈ bank x a u, E x 14 i j) ≤ deg x 14 j+deficit x j := by
    have w := sum_le_sum_of_subset_of_nonneg (f:=E x 14 j) (subset_univ (bank x a u)) (fun i _ _ => eNonneg x 14 j i)
    rw [sum_congr rfl (fun i _ => Esymm x 14 i j)];exact w.trans (le_add_of_nonneg_right (show 0 ≤ deficit x j by unfold deficit;have := cap18 g j;omega))
  have s := sum_le_sum z;rw [sum_comm] at s
  have k := sum_add_sum_compl (bank x a u) (fun i => deg x 14 i+deficit x i)
  have tot : (∑ i, (deg x 14 i+deficit x i))=N x 14+(270-N x 18) := by
    unfold deficit N;rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin];norm_num
  rw [tot] at k
  have o : 20 ≤ ∑ i ∈ bank x a u, ticketBill x a u i := by omega
  unfold ticketBill at o;rw [sum_add_distrib] at o;omega

end A25.EvenCase