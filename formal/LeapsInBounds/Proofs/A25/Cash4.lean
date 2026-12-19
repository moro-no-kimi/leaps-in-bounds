import LeapsInBounds.Proofs.A25.ZeroFare4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

def windfall (x : Code 54) (i : I) (a : J) : ℤ :=
  if deg x 18 i=4 ∧ 3 ≤ deg x 16 i then 2*opposite4 x i a else 0
def mint (x : Code 54) (i : I) (a : J) : ℤ :=
  2*deg x 14 i+8*blind x i a+windfall x i a
noncomputable def cash (x : Code 54) (i : I) (a : J) :=
  if mate x i=i then mint x i a else tariff x i a
lemma cashSolo (z : ∀ v, D x i v<20) (a : J) : cash x i a=mint x i a := by
  rcases matchCases x i with ⟨r,_⟩|e
  · rw [cash,ite_eq_left r]
  exact (not_lt.mpr e (z _)).elim
lemma cashFar (g : Good x) (e : 20 ≤ D x i j) (a : J) : cash x i a=tariff x i a := by
  have n : j≠i := by rintro rfl;rw [Dself] at e;omega
  rw [cash,matchEq g e,ite_eq_right n]
lemma windNN (x : Code 54) (i : I) (a : J) : 0 ≤ windfall x i a := by
  unfold windfall opposite4;split_ifs <;> decide
lemma cashMin (z : ∀ v, D x i v<20) (a : J) : 2*deg x 14 i+8*blind x i a ≤ cash x i a := by
  rw [cashSolo z,mint];exact le_add_of_nonneg_right (windNN x i a)
lemma cashPos (g : Good x) (i : I) (a : J) : 0 ≤ cash x i a := by
  rcases matchCases x i with ⟨r,z⟩|e
  · have := cashMin z a;have := deg_nn x 14 i;have := blindNN x i a;omega
  rw [cashFar g e];exact tariffPos g i a
lemma cashBlock (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ C)
    (t : ∀ j ∉ bank x a u, D x i j < 18) : 8 ≤ cash x i a := by
  rcases matchCases x i with ⟨_,z⟩|e
  · have := blindTip (p.sub hi) t;have := cashMin z a;have := deg_nn x 14 i;omega
  rw [cashFar g e];exact tariffBlock g hu p hi t
lemma windHit (hi : i ∈ bank x a u) (d : deg x 18 i=4)
    (e : (∑ j ∈ (bank x a u)ᶜ, E x 18 i j)=4) : opposite4 x i a=1 := by
  have z (j : I) : (if D x i j=18 then X x j a else 0)=u*E x 18 i j-2*u*(if j ∈ (bank x a u)ᶜ then E x 18 i j else 0) := by
    by_cases h : j ∈ bank x a u
    · simp [notMem_compl.mpr h,onBank.mp h,E]
    have t : X x j a= -u := by have := Xpm x j a;rw [onBank] at h;rw [onBank] at hi;have := Xpm x i a;omega
    rw [ite_eq_left (mem_compl.mpr h),t];unfold E;split <;> ring
  have p : Y x i a=u*4-2*u*∑ j ∈ (bank x a u)ᶜ, E x 18 i j := by
    unfold Y vec shell;rw [sum_filter];simp only [z,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter];unfold deg at d;rw [d]
  rw [e,← onBank.mp hi] at p
  unfold opposite4;rw [ite_eq_left (by rw [p];ring)]
lemma cashTicket (g : Good x) (short : ∀ j, D x i j < 20) (hi : i ∈ bank x a u)
    (q : ∑ j ∈ bank x a u, gap x i j=6) :
    2*outTokens x a u i ≤ 6+cash x i a := by
  have := cashMin short a;have := blindNN x i a
  have u0 := outLimit x a u i
  have top := cap18 g i
  by_cases f : deg x 18 i=5
  · have h : outTokens x a u i ≤ 3+deg x 14 i+deficit x i := (oneTicket g short hi q).1
    unfold deficit at h;omega
  by_cases d : deg x 18 i=4
  · by_cases v : outTokens x a u i=4+deg x 14 i
    · have l : 3 ≤ deg x 16 i ∧ (∑ j ∈ (bank x a u)ᶜ, E x 18 i j)=4 := by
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
        have := t 16;have := sum_nonneg (s:=(bank x a u)ᶜ) fun j _ => eNonneg x 16 i j
        unfold outTokens at v;rw [sum_add_distrib] at v;omega
      rw [cashSolo short,mint,windfall,ite_eq_left ⟨d,l.1⟩,windHit hi d l.2];omega
    omega
  omega

end A25.EvenCase
