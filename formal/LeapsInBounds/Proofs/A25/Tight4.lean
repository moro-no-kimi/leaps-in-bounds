import LeapsInBounds.Proofs.A25.Trace4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma tightCells (g : Good x) (b : B x = 576) :
    (12 ≤ ∑ a, ev x a) ∧ (∑ a, ev x a) ≤ 13 ∧ ∀ a c, t x a c ^ 2 = floorPair x a c := by
  have h : energy x = 74052 := by rw [energy_eq g,b]; decide
  have all := floorTotal x
  have y := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun c _ => small_pair54 x a c))
  change (∑ a, ∑ c, floorPair x a c) ≤ energy x at y
  have eq : (∑ a, ∑ c, floorPair x a c) = 74052 := le_antisymm (y.trans_eq h) all
  have lo : 4*(625-50*(∑ a, ev x a)+2*(∑ a, ev x a)^2)+25*2912 = 74052 := by
    unfold floorPair at eq
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,ite_true,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at eq
    nlinarith only [eq]
  refine ⟨by nlinarith only [lo,sq_nonneg ((∑ a, ev x a)-12)],by nlinarith only [lo,sq_nonneg ((∑ a, ev x a)-13)],?_⟩
  intro a c
  let F (a c : J) := t x a c ^ 2 - floorPair x a c
  have nn (a c : J) : 0 ≤ F a c := sub_nonneg.mpr (small_pair54 x a c)
  have u := single_le_sum (s:=univ) (f:=fun i => ∑ j, F i j) (fun i _ => sum_nonneg (fun j _ => nn i j)) (mem_univ a)
  have z := (single_le_sum (s:=univ) (f:=F a) (fun j _ => nn a j) (mem_univ c)).trans u
  unfold F at z; simp only [sum_sub_distrib] at z; unfold energy at h; rw [h,eq] at z
  have := small_pair54 x a c; unfold floorPair at *; omega
lemma tightRow (g : Good x) (b : B x = 576) (a : J) :
    (∑ c, resid x a c ^ 2) ≤ 48 ∧ ∀ c, resid x a c = -2 ∨ resid x a c = 0 ∨ resid x a c = 2 := by
  obtain ⟨l,u,e⟩ := tightCells g b
  have z (c : J) : resid x a c ^ 2 = 4*(1-ev x a-ev x c+2*ev x a*ev x c) - if a=c then 4 else 0 := by
    by_cases ne : a=c
    · subst c; rcases Int.emod_two_eq_zero_or_one (ones x a) with r|r <;> norm_num [resid,tdiag,ev,r]
    simp [resid,ne,e a c,floorPair]
  constructor
  · simp only [z,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
    rcases show ev x a = 0 ∨ ev x a = 1 by unfold ev; omega with h|h <;> rw [h] <;> omega
  intro c
  have h : resid x a c ^ 2 = 0 ∨ resid x a c ^ 2 = 4 := by
    by_cases ne : a=c
    · subst c; simp [resid,tdiag]
    rw [z,ite_eq_right ne]
    rcases show ev x a = 0 ∨ ev x a = 1 by unfold ev; omega with ha|ha <;>
      rcases show ev x c = 0 ∨ ev x c = 1 by unfold ev; omega with hc|hc <;> rw [ha,hc] <;> decide
  rcases h with h|h
  · right; left; nlinarith only [h]
  rcases le_total (resid x a c) 0 with y|y
  · left; nlinarith only [h,y]
  right; right; nlinarith only [h,y]

end A25.EvenCase
