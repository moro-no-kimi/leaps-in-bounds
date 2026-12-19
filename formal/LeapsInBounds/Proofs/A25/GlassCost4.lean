import LeapsInBounds.Proofs.A25.GlassBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma glassCost (g : Good x) (h : missing x=0) (k : parityCount x≤11)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) :
    4 ≤ (∑ i ∈ bank x a u, shut x a u i) ∨
    30 ≤ N x 14+(∑ i, residualD x i)+5*(∑ i ∈ bank x a u, shut x a u i) ∨
    52 ≤ N x 14+4*(∑ i, residualD x i)+2*Loose x+2*N x 20+2*N x 22+12*(∑ i ∈ bank x a u, shut x a u i) := by
  by_cases z : 4 ≤ (∑ i ∈ bank x a u, shut x a u i)
  · exact .inl z
  have top (C : Finset I) (w : I → ℤ) (p : shard x a u C w) : C.card=6 ∨ 8≤C.card := by
    have := glassEven g h k hu m p;have := (shardFour g hu p).1
    by_contra! l;have d : C.card=4 := by omega
    have r := sum_le_sum_of_subset_of_nonneg (f:=shut x a u) p.sub fun i _ _ => shutNN x a u i
    rw [sum_congr rfl (fun i hi => shutOne (blockedFour g hu p d i hi)),sum_const,nsmul_eq_mul,d] at r;omega
  have q := glassPack g hu top m (fun i => sixPay x a u i+5*shut x a u i)
    (fun i => bluePay x a u i+12*shut x a u i)
    (fun i => add_nonneg (sixNN x a u i) (mul_nonneg (by decide) (shutNN x a u i)))
    (fun i => add_nonneg (bluePos g a u i).2.2.1 (mul_nonneg (by decide) (shutNN x a u i)))
    (by rintro C ⟨c,w,p⟩;rw [sum_add_distrib,← mul_sum];exact glassSix g hu m p c)
    (fun C w p t => glassBill g hu m p (by have := top C w p;omega))
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have := offBound x a u;have := slimTotal g a u
  unfold sixPay at q;simp only [sum_add_distrib,← mul_sum] at q;omega
theorem glassPressure (g : Good x) (h0 : missing x=0) (k : parityCount x≤11) {t : ℤ}
    (p : t≤4) (b : N x 14+(∑ i, residualD x i)+5*(t-1)<30)
    (c : N x 14+4*(∑ i, residualD x i)+2*Loose x+2*N x 20+2*N x 22+12*(t-1)<52) :
    2*t*parityCount x ≤ 2*(Lit x+5*(∑ v, zen x v))+6*N x 22 := by
  have l (a : J) (z : ev x a=1) : 2*t ≤ ∑ v, visor x 2 v a := by
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    have f (i : I) (hi : i ∈ bank x a u) : 2*shut x a u i ≤ visor x 2 i a := by
      unfold shut;split
      · rename_i h;rw [mul_one];rcases matchCases x i with ⟨y,_⟩|e
        · exact visorSolo g hu m hi h y 2
        rcases farKind g e with l|l
        · exact visorShort g l hi h 2
        exact visorLong g l (blockedPair g e hi h).2 2
      rw [mul_zero];exact visorNN x (by decide) i a
    have y := (sum_le_sum f).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => visorNN x (by decide) v a))
    rw [← mul_sum] at y;have := glassCost g h0 k hu m;omega
  have := visorLit g 2 t (by decide) l;omega

end A25.EvenCase
