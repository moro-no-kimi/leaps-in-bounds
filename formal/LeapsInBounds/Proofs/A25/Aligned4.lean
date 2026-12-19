import LeapsInBounds.Proofs.A25.NoThirty4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def liftR (x : Code 54) (a b : J) := resid x a b + 2*diagU a b
lemma liftRev (x : Code 54) (a b : J) : liftR x a b = liftR x b a := by
  unfold liftR diagU; rw [resRev]; simp only [eq_comm (a:=a)]
lemma endCells (g : Good x) (a0 : A x = 44) (b0 : B x = 584) :
    (∑ a, ev x a) = 11 ∧ (∀ a, s x a ^ 2 = 4*ev x a) ∧
    ∀ a b, liftR x a b ^ 2 = 4*(1-ev x a-ev x b+2*ev x a*ev x b) := by
  have h : energy x = 74068 := by rw [energy_eq g,b0]; decide
  have y := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun c _ => small_pair54 x a c))
  change (∑ a, ∑ c, floorPair x a c) ≤ energy x at y
  have all : (∑ a, ∑ c, floorPair x a c) = 4*(625-50*(∑ a, ev x a)+2*(∑ a, ev x a)^2)+25*2912 := by
    unfold floorPair
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]; ring
  have z := sum_le_sum (s:=univ) (fun a _ => a_small54 x a); rw [← mul_sum,← show A x = ∑ a, s x a ^ 2 from rfl] at z
  have k : (∑ a, ev x a) = 11 := by nlinarith only [all,y,h,a0,z,sq_nonneg ((∑ a, ev x a)-11)]
  rw [k] at all; norm_num at all
  refine ⟨k,?_,?_⟩
  · intro a
    have l := single_le_sum (s:=univ) (f:=fun v => s x v ^ 2 - 4*ev x v) (fun v _ => sub_nonneg.mpr (a_small54 x v)) (mem_univ a)
    rw [sum_sub_distrib,← mul_sum,k] at l; unfold A at a0; have := a_small54 x a; omega
  intro a c
  by_cases e : a=c
  · subst c; rcases Int.emod_two_eq_zero_or_one (ones x a) with u|u <;> norm_num [liftR,diagU,resid,tdiag,ev,u]
  let F (a c : J) := t x a c ^ 2 - floorPair x a c
  have nn (a c : J) : 0 ≤ F a c := sub_nonneg.mpr (small_pair54 x a c)
  have u := single_le_sum (s:=univ) (f:=fun i => ∑ j, F i j) (fun i _ => sum_nonneg (fun j _ => nn i j)) (mem_univ a)
  have l := (single_le_sum (s:=univ) (f:=F a) (fun j _ => nn a j) (mem_univ c)).trans u
  unfold F at l; simp only [sum_sub_distrib] at l; unfold energy at h; rw [h,all] at l
  have s := small_pair54 x a c; simp only [liftR,diagU,resid,floorPair,ite_eq_right e,sub_zero,mul_zero,add_zero] at l s ⊢; omega

def same3 (x : Code 54) (a b c : J) := ev x a * ev x b * ev x c + (1-ev x a)*(1-ev x b)*(1-ev x c)
lemma spinCell (α β γ m n u v w : ℤ) (h : α=0 ∨ α=1) (j : β=0 ∨ β=1) (k : γ=0 ∨ γ=1)
    (x : m^2=4*α) (z : n^2=4*γ) (a : u^2=4*(1-α-β+2*α*β)) (b : v^2=4*(1-β-γ+2*β*γ))
    (c : w^2=4*(1-γ-α+2*γ*α)) :
    22*(u*v*w)+3*(u*m*(v*n)) ≤ 176*(α*β*γ+(1-α)*(1-β)*(1-γ))+6*β*(w*(n*m)) := by
  have two (i : ℤ) (e : i^2 = 4) : i=2 ∨ i= -2 := by
    rcases le_total i 0 with y|y
    · right; nlinarith only [e,y]
    left; nlinarith only [e,y]
  rcases h with rfl|rfl <;> rcases j with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num at x z a b c ⊢ <;>
    subst_vars <;> norm_num
  all_goals rcases two _ a with rfl|rfl <;> rcases two _ b with rfl|rfl <;> rcases two _ c with rfl|rfl
  all_goals first | decide | (rcases two _ x with rfl|rfl <;> rcases two _ z with rfl|rfl <;> decide)

end A25.EvenCase