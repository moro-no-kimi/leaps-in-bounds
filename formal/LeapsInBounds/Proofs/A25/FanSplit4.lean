import LeapsInBounds.Proofs.A25.FanTilt4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma pinpoint (L : J → ℤ) (a : J) (σ : ℤ) (s : σ=1 ∨ σ= -1) (t : 24 ≤ σ*L a)
    (h : ip L L ≤ 576) :
    576 ≤ ip L L ∧ ∀ f : J → ℤ, ip f L = 24*σ*f a := by
  have n (b : J) (_ : b ∈ univ) : 0 ≤ L b * L b := mul_self_nonneg _
  have z := single_le_sum n (mem_univ a)
  change L a*L a ≤ ip L L at z
  have low : 576 ≤ L a * L a := by rcases s with rfl|rfl <;> nlinarith only [t]
  have eq : L a = 24*σ := by rcases s with rfl|rfl <;> nlinarith only [t,z,h]
  have off (b : J) (_ : b ∈ univ) (ne : b ≠ a) : L b = 0 := by
    have l := sum_le_sum_of_subset_of_nonneg (f:=fun k => L k * L k) (subset_univ ({b,a} : Finset J)) (fun j hj _ => n j hj)
    simp [ne] at l; unfold ip at h; nlinarith only [h,low,l]
  refine ⟨by omega,?_⟩
  intro f; unfold ip; rw [sum_eq_single_of_mem a (mem_univ a) (fun b hb ne => by rw [off b hb ne,mul_zero]),eq]; ring

lemma tipPin (v w y : J → ℤ) (a : J) (σ : ℤ) (q : σ=1 ∨ σ= -1)
    (z : ip v v=384) (t : v a=16) (l : ip w w ≤ 48) (f : w a= -4*σ) (r : ip v w=0)
    (e : ip y v=0) (d : ip y w= -4) (_s : y a=1 ∨ y a= -1) : False := by
  let L (b : J) := σ*v b-2*w b
  have h : ip L L=σ^2*ip v v+4*ip w w-4*σ*ip v w := by
    unfold L ip;simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib];apply sum_congr rfl;intro b _;ring
  have u : ip y L=σ*ip y v-2*ip y w := by
    unfold L ip;simp only [mul_sum,← sum_sub_distrib];apply sum_congr rfl;intro b _;ring
  have n : 24 ≤ σ*L a := by unfold L;rw [t,f];rcases q with rfl|rfl <;> decide
  have m : ip L L ≤ 576 := by rw [h,z,r];rcases q with rfl|rfl <;> norm_num <;> omega
  have x := (pinpoint L a σ q n m).2 y
  rw [e,d] at u;rcases q with rfl|rfl <;> omega
/-- The five stars of a full fan cannot all have the same sign vector. -/
theorem splitFan (g : Good x) (p : fan x i) (s : J → ℤ) : ¬ uniformTips x i s := by
  intro u
  obtain ⟨a,j,e,sa,t,b⟩ := privateArm g p u
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (shell x i 16).card by have := shell_card x i 16;have := p.1;omega)
  have l := braceTail g p u e b (mem_filter.mp hw).2
  have y : braceFan x i j s a= -4*X x i a := by unfold braceFan;omega
  exact tipPin _ _ _ a _ (Xpm x i a) (beamNorm g p u e b) (beamSite x p e a) (braceNorm g p u e) y
    (braceBeam g p u b) l.2 l.1 (Xpm x w a)

def contact (x : Code 54) (i j : I) : Prop := ∃ k, D x i k=18 ∧ k≠j ∧
  ∃ v ∈ arms x k i, ∃ w ∈ arms x j i, 14 ≤ D x v w

/-- Each group, not just the fan as a whole, pays a cross-arm gap. -/
theorem fanContact (g : Good x) (p : fan x i) (e : D x i j=18) : contact x i j := by
  by_contra bad;apply splitFan g p (signStar x j);intro k f
  by_cases n : k=j
  · rw [n]
  symm;apply sideCleanEq g p e f n;intro v hv w hw
  have ne : v≠w := by
    rintro rfl;have := sideOther x p e f n hv;have := (memArms.mp hw).2;omega
  have r : ¬ 14 ≤ D x v w := fun l => bad ⟨k,f,n,v,hv,w,hw,l⟩
  have := g v w ne;omega

end A25.EvenCase