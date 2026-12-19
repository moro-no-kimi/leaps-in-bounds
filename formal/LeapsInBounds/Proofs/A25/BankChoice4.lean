import LeapsInBounds.Proofs.A25.ShardBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

lemma regularShort (g : Good x) (d : N x 18=270) (i j : I) : D x i j<20 := by
  rcases regularLengths g d i j with h|h|h|h|h
  · subst j;rw [Dself];decide
  all_goals omega
lemma regularBank (g : Good x) (d : N x 18=270) (a : J) : s x a=0 ∨ s x a=2 ∨ s x a= -2 := by
  have r := bank28 g (.inl rfl) (regularLight g d a 1)
  have l := bank28 g (.inr rfl) (regularLight g d a (-1))
  have := bankSize x a (u:=1) (.inl rfl);have := bankSize x a (u:= -1) (.inr rfl);omega
lemma bankDot (x : Code 54) (a : J) (hu : u=1 ∨ u= -1) :
    2*(∑ i ∈ bank x a u, deg x 14 i)=N x 14+u*(∑ i, deg x 14 i*X x i a) := by
  have h (i : I) : 2*(if X x i a=u then deg x 14 i else 0)=deg x 14 i+u*(deg x 14 i*X x i a) := by
    rcases hu with rfl|rfl <;> rcases Xpm x i a with q|q <;> rw [q] <;> norm_num <;> ring
  unfold bank N;rw [sum_filter,mul_sum, mul_sum,← sum_add_distrib];exact sum_congr rfl fun i _ => h i
lemma bankSkew (g : Good x) (d : N x 18=270) (n : ℤ)
    (h : ∀ a u, u=1 ∨ u= -1 → (bank x a u).card=28 → n ≤ ∑ i ∈ bank x a u, deg x 14 i) :
    (2*n-N x 14)*A x ≤ 2*(∑ i, deg x 14 i*H x i) := by
  have y (a : J) : (2*n-N x 14)*s x a^2 ≤ 2*((∑ i, deg x 14 i*X x i a)*s x a) := by
    rcases regularBank g d a with l|l|l
    · rw [l];simp
    · have q := h a 1 (.inl rfl) (by have := bankSize (u:=1) x a (.inl rfl);omega)
      have := bankDot (u:=1) x a (.inl rfl);rw [l];omega
    have q := h a (-1) (.inr rfl) (by have := bankSize (u:= -1) x a (.inr rfl);omega)
    have := bankDot (u:= -1) x a (.inr rfl);rw [l];omega
  have z := sum_le_sum (s:=univ) fun a _ => y a
  rw [← mul_sum,← mul_sum] at z
  simp only [sum_mul,mul_assoc] at z;rw [sum_comm] at z
  unfold H A;simp only [mul_sum] at z ⊢;exact z

lemma bankChoice (g : Good x) (d : N x 18=270) :
    ∃ a u, (u=1 ∨ u= -1) ∧ (bank x a u).card=28 ∧ (∑ i ∈ bank x a u, deg x 14 i)<24 := by
  by_contra! none
  have h := bankSkew g d 24 none
  have m (i : I) : deg x 14 i*H x i+4*deg x 14 i^2 ≤ 18*deg x 14 i := by
    rw [(regular54 g d i).2.2.2];nlinarith only [mul_nonneg (deg_nn x 14 i) (deg_nn x 16 i)]
  have t := sum_le_sum (s:=univ) fun i _ => m i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at t
  change _+4*bSquare x ≤ 18*N x 14 at t
  have b := degreeProjection g (-8)
  obtain ⟨s,a,e⟩ := regularTotals g d
  have f := scoreFloor g;have := columnTrade g;have := (parity54 g).1;have := countEven x 14 (by decide)
  have y : N x 14 ≤ 32 := by omega
  have z : 0 ≤ N x 14 := sum_nonneg fun i _ => deg_nn x 14 i
  have q : N x 14 ^ 2+76*N x 14 ≤ 108*N x 14 := by nlinarith only [mul_nonneg z (sub_nonneg.mpr y)]
  have l : (416-10*N x 14)*A x ≤ 108*N x 14 := by linarith only [q,b,h,t]
  have u : (N x 14 ≤ 26 ∧ 156 ≤ 416-10*N x 14 ∧ 20 ≤ A x) ∨
      (N x 14 ≤ 24 ∧ 176 ≤ 416-10*N x 14 ∧ 16 ≤ A x) ∨
      (N x 14 ≤ 20 ∧ 216 ≤ 416-10*N x 14 ∧ 12 ≤ A x) ∨
      (N x 14 ≤ 30 ∧ 116 ≤ 416-10*N x 14 ∧ 28 ≤ A x) ∨
      (N x 14=32 ∧ A x=44) := by omega
  rcases u with ⟨r,v,w⟩|⟨r,v,w⟩|⟨r,v,w⟩|⟨r,v,w⟩|⟨r,v⟩
  all_goals first | (rw [r,v] at l;omega) | (have := mul_le_mul v w (by omega) (by omega);omega)

end A25.EvenCase