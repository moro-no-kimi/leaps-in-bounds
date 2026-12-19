import LeapsInBounds.Proofs.A25.SplitTone4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {f h : J → ℤ}
lemma splitFour (sites : ∀ v, splitSite f h v) (act : ∀ v, s x v=2*h v) (a b : J) : 4 ∣ remainder x f h a b := by
  have e (v : J) : ev x v=h v*h v := by
    have y := act v;rw [s_eq] at y;norm_num at y
    unfold ev;rcases sites v with ⟨_,l⟩|⟨_,l|l⟩ <;> rw [l] at y ⊢ <;> omega
  have z := liftMod x a b;rw [withinEq,e,e] at z
  unfold remainder
  rcases sites a with ⟨u|u,v⟩|⟨u,v|v⟩ <;> rcases sites b with ⟨w|w,y⟩|⟨w,y|y⟩ <;>
    rw [u,v,w,y] <;> rw [v,y] at z <;> norm_num at z ⊢ <;> omega
lemma unalignedCost (g : Good x) (sites : ∀ v, splitSite f h v) (act : ∀ v, s x v=2*h v)
    (no : ¬ Frame x f h) : 60 ≤ rCost x f h := by
  obtain ⟨i,z⟩ := leanRootExists g
  have q (a : J) : 2*(1-X x i a*signStar x i a) ≤ ∑ b, |remainder x f h a b| := by
    have pm := starPM g z.1 a;have u := Xpm x i a
    by_cases y : X x i a=signStar x i a
    · have m : 0 ≤ ∑ b, |remainder x f h a b| := sum_nonneg fun _ _ => abs_nonneg _
      rcases u with u|u <;> rw [u] <;> omega
    have w : X x i a*signStar x i a= -1 := by rcases u with u|u <;> rw [u] <;> omega
    rw [w]
    rcases sites a with ⟨d,_⟩|⟨fa,r⟩
    · have l : ¬ 8 ∣ ∑ b, remainder x f h a b := fun e => no ⟨sites,act,a,d,e⟩
      have m : 4 ∣ ∑ b, remainder x f h a b := dvd_sum fun b _ => splitFour sites act a b
      have v := abs_le.mp (abs_sum_le_sum_abs (remainder x f h a) univ);omega
    have e : ev x a=1 := by
      have h0 := act a;rw [s_eq] at h0;norm_num at h0;unfold ev;omega
    have v := driftHit g z a e y
    have t : drift x a=2*∑ b, |remainder x f h a b| := by
      unfold drift;rw [mul_sum];apply sum_congr rfl;intro b _
      rw [show 2*liftR x a b-s x a*s x b=2*remainder x f h a b by unfold remainder;rw [act,act,fa];ring,abs_mul];norm_num
    omega
  have t := sum_le_sum (s:=univ) fun a _ => q a
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  have e := sideRoot x z.1;unfold ip at e;rw [e] at t;unfold rCost;omega

theorem splitCost (g : Good x) (f h : J → ℤ) (sites : ∀ v, splitSite f h v) (act : ∀ v, s x v=2*h v) :
    40 ≤ rCost x f h := by
  by_cases m : Frame x f h
  · exact frameCost g m
  have := unalignedCost g sites act m;omega

def fixedSites (x : Code 54) := univ.filter fun a => ev x a=1 ∧ drift x a<16
theorem fixedTen (g : Good x) : (fixedSites x).card ≤ 10 := by
  obtain ⟨i,z⟩ := leanRootExists g
  have l (a : J) : (if a ∈ fixedSites x then (2:ℤ) else 0) ≤ 1+X x i a*signStar x i a := by
    have := starPM g z.1 a
    split
    · rename_i h;obtain ⟨w,y⟩ := (mem_filter.mp h).2
      have d : X x i a=signStar x i a := by by_contra n;have := driftHit g z a w n;omega
      rcases Xpm x i a with u|u <;> rw [u] <;> omega
    rcases Xpm x i a with u|u <;> rw [u] <;> omega
  have t := sum_le_sum (s:=univ) fun a _ => l a
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin] at t
  have e := sideRoot x z.1;unfold ip at e;rw [e] at t;simp at t;omega

end A25.EvenCase
