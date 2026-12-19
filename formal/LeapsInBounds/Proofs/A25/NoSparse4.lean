import LeapsInBounds.Proofs.A25.Mute4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma doubleTax (g : Good x) (m : missing x=32) (r : J) (i : I)
    (thin : (∑ a ∈ quiet x, ∑ b ∈ quiet x, snag (toneM x) r a b) ≤ 7)
    (hp : (∑ a ∈ quiet x, highPitch x i a)=2) :
    2*(∑ a ∈ quiet x, highPitch x i a*charge x r a) ≤ 240 := by
  let T := quiet x
  let F := highPitch x i
  let E := snag (toneM x) r
  have bin (a : J) : F a=0 ∨ F a=1 := by unfold F highPitch;split <;> simp
  have bound (a b : J) : F a*E a b+F b*E b a ≤ E a b+F a*F b := by
    have y : E b a=E a b := snagRev _ (toneRev x) _ _ _
    rw [y]; have l : E a b=0 ∨ E a b=1 := snag01 _ _ _ _
    rcases bin a with t|t <;> rcases bin b with v|v <;> rw [t,v] <;> omega
  have z := sum_le_sum (s:=T) (fun a _ => sum_le_sum (s:=T) (fun b _ => bound a b))
  simp only [sum_add_distrib] at z
  rw [sum_comm (f:=fun a b => F b*E b a)] at z
  have q : ∑ a ∈ T, ∑ b ∈ T, F a*F b=4 := by rw [← sum_mul_sum];change (∑ a ∈ quiet x, highPitch x i a)*(∑ a ∈ quiet x, highPitch x i a)=4;rw [hp];decide
  rw [q] at z; simp only [← mul_sum] at z
  have w : (∑ a ∈ T, F a*due x a) ≤ 32 := by
    have h := taxBudget g m 0; rw [← sum_filter] at h
    apply le_trans _ h; apply sum_le_sum; intro a _
    have p : 0 ≤ due x a := sum_nonneg fun b _ => by unfold tax; positivity
    rcases bin a with l|l <;> rw [l] <;> omega
  have j (a : J) : F a*charge x r a=16*(F a*∑ b ∈ T, E a b)+F a*due x a := by unfold charge T E; ring
  change 2*(∑ a ∈ T, F a*charge x r a) ≤ 240
  simp only [j,sum_add_distrib,← mul_sum];unfold T E at *;omega

/-- Every regular 54-word code has a full fan. -/
theorem noSparse (g : Good x) (d : N x 18=270) (s : sparse x) : False := by
  obtain ⟨a0,k0,_,_,_,m⟩ := solePair g d s
  obtain ⟨i,j,k,ne,b,c,v,low⟩ := pickCenter g d s
  obtain ⟨r,hr,t⟩ := thinSwitch g d s
  have u := levelEight g d s i j k ne b c v r hr t
  have y := (pitchCount g d i j k ne b c v).1
  have h : (∑ a ∈ quiet x, highPitch x i a)=2 := by
    unfold quiet; rw [sum_filter,← y]; apply sum_congr rfl;intro a _
    rcases classVal x a with l|l
    · rw [ite_eq_left l]
    have f := low a l; simp [l,highPitch,not_le.mpr f]
  have p (a : J) (ha : a ∈ quiet x) : 64*highPitch x i a ≤ highPitch x i a*charge x r a := by
    have l := fitPitch x a0 k0 i r hr a ha; rw [u] at l
    have q := le_abs_self (|pulse x i a|-8)
    unfold highPitch; split <;> omega
  have l := sum_le_sum p; rw [← mul_sum,h] at l
  have := doubleTax g m r i t h; omega

end A25.EvenCase
