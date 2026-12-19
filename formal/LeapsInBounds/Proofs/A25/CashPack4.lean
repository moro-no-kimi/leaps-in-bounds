import LeapsInBounds.Proofs.A25.CashBlock4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma cashShard (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w)
    (b : (bank x a u).card=28) :
    8*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, cash x i a := by
  have t := (shardFour g hu p).1
  by_cases m : C.card=4
  · have := cashFour g hu p m;omega
  by_cases n : C.card=5
  · obtain ⟨i,hi,l⟩ := fiveSpoke g hu p n
    have r := cashSpoke g hu l b.le;rw [insert_erase hi] at r;omega
  by_cases d : C.card=6
  · rcases doubleHeavy g hu p d with ⟨f,r,l⟩|⟨i,hi,j,hj,ne,s,t⟩
    · have := cashCap g hu r l d b;omega
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun k => cash x k a) (show ({i,j} : Finset I) ⊆ C by simp [insert_subset_iff,hi,hj]) (fun k _ _ => cashPos g k a)
    rw [sum_pair ne] at z;have := cashHeavy g hu p hi s;have := cashHeavy g hu p hj t;omega
  by_cases l : ∀ i ∈ C, 6*w i ≤ ∑ j, w j
  · have := cappedGap g hu p l;have := sum_nonneg (s:=C) fun i _ => cashPos g i a;omega
  push Not at l;obtain ⟨i,hi,h⟩ := l
  have := cashHeavy g hu p hi h
  have := single_le_sum (f:=fun k => cash x k a) (fun k _ => cashPos g k a) hi;omega

lemma cashPack (g : Good x) (hu : u=1 ∨ u= -1) (b : (bank x a u).card=28)
    (_h : 24 ≤ (bank x a u).card) :
    8*(7*((bank x a u).card:ℤ)-192) ≤ ∑ i ∈ bank x a u, cash x i a := by
  obtain ⟨F,n,q,r⟩ := shardPack g hu (Subset.refl (bank x a u)) ((bank x a u).card-24) (by omega)
  have incl : F.biUnion id ⊆ bank x a u := biUnion_subset.mpr (fun C hc => (q C hc).1)
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint id := fun C hc B hb ne => r C hc B hb ne
  have d := card_le_card incl;rw [card_biUnion dis] at d
  have v : ∑ C ∈ F, (C.card:ℤ) ≤ ((bank x a u).card:ℤ) := by exact_mod_cast d
  have k := sum_le_sum_of_subset_of_nonneg (f:=fun i => cash x i a) incl fun i _ _ => cashPos g i a
  rw [sum_biUnion dis] at k
  have y (C : Finset I) (hc : C ∈ F) : 8*(8-(C.card:ℤ)) ≤ ∑ i ∈ C, cash x i a := by
    obtain ⟨w,p⟩ := (q C hc).2.2;exact cashShard g hu p b
  have z := (sum_le_sum y).trans k
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,n] at z
  omega
def weakCash (x : Code 54) : Prop := N x 14+2*Slack x+2*N x 20+2*N x 22 < 52
lemma cashBright (g : Good x) (hu : u=1 ∨ u= -1) (b : (bank x a u).card=28)
    (l : lightBank x a u) (e : weakCash x) : 48 ≤ ∑ i ∈ bank x a u, cash x i a := by
  have h := pinPack g hu l b (fun i => cash x i a) (cornerPay x a u) 16 (fun v => cashPos g v a)
    (cornerNN g a u) (by rintro C ⟨m,w,p⟩;exact cashCap g hu p (fun v _ => shardCap g hu p l v) m b)
    (fun _ _ => cornerNormal g hu l b)
  have := cornerTotal g a u;unfold weakCash at e;omega
lemma cashSite (g : Good x) (a : J) : 32*ev x a ≤ ∑ i, pref x i a*cash x i a ∧
    (weakCash x → 48*ev x a ≤ (∑ i, pref x i a*cash x i a)+8*(∑ i, visor x 1 i a)) := by
  have vs := sum_nonneg (s:=univ) fun i _ => visorNN x (show (0:ℤ)≤1 by decide) i a
  have pos (i : I) : 0 ≤ pref x i a*cash x i a := mul_nonneg (by unfold pref;split <;> decide) (cashPos g i a)
  rcases classVal x a with t|t
  · have := sum_nonneg (s:=univ) fun i _ => pos i;omega
  obtain ⟨u,hu,b⟩ := oddSite x a t
  have m := le_antisymm (allBanks g a hu) b
  have h := cashPack g hu m (by omega)
  have z : u*s x a=2 := by have := bankSize x a hu;rcases hu with rfl|rfl <;> norm_num at * <;> omega
  have y := sum_le_sum_of_subset_of_nonneg (f:=fun i => pref x i a*cash x i a) (subset_univ (bank x a u)) fun i _ _ => pos i
  rw [sum_congr rfl (fun i hi => show pref x i a*cash x i a=cash x i a by rw [pref,onBank.mp hi,z,ite_eq_left rfl,one_mul])] at y
  refine ⟨by omega,fun e => ?_⟩
  by_cases l : lightBank x a u
  · have := cashBright g hu m l e;omega
  have := visorDark g hu m l;omega

noncomputable def cashes (x : Code 54) (i : I) := ∑ a, pref x i a*cash x i a
lemma cashTotal (g : Good x) : 32*parityCount x ≤ ∑ i, cashes x i := by
  have t := sum_le_sum (s:=univ) fun a _ => (cashSite g a).1
  rw [← mul_sum,sum_comm] at t;exact t

end A25.EvenCase
