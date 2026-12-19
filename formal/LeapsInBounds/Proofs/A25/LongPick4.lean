import LeapsInBounds.Proofs.A25.ExactPay4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma longPick (g : Good x) (L : Finset J) (k : 2*(L.card:ℤ)+3*N x 22 < 2*parityCount x) :
    ∃ a, ev x a=1 ∧ a∉L ∧ ∀ i j, D x i j=22 → x i a≠x j a := by
  let f (i : I) (a : J) := deg x 22 i*Z x i (mate x i) a
  have pn (i : I) (a : J) : 0 ≤ f i a := mul_nonneg (deg_nn x 22 i) (by unfold Z;split <;> decide)
  have t (i : I) (_ : i ∈ univ) : (∑ a, f i a)=3*deg x 22 i := by
    unfold f;rw [← mul_sum,sizeZ]
    rcases matchCases x i with ⟨m,z⟩|e
    · rw [(slackSolo z m).2.2];ring
    rcases farKind g e with h|h
    · rw [(slack20 g h).2.2];ring
    rw [h];ring
  by_contra! bad
  have h (a : J) (_ : a ∈ univ) : 2*ev x a ≤ (if a∈L then 2 else 0)+(∑ i, f i a) := by
    have u := sum_nonneg (s:=univ) fun i _ => pn i a
    rcases classVal x a with b|b
    · split <;> omega
    split
    · omega
    rename_i outside;obtain ⟨i,j,e,p⟩ := bad a b outside
    have d : D x j i=22 := by rw [Dsymm,e]
    have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
    have l := sum_le_sum_of_subset_of_nonneg (f:=fun v => f v a) (subset_univ {i,j}) (fun v _ _ => pn v a)
    have v (r s : I) (o : D x r s=22) (y : x r a=x s a) : f r a=1 := by
      unfold f;rw [(slack22 g o).2.2,matchEq g (by omega : 20 ≤ D x r s),Z,ite_eq_left y,one_mul]
    rw [sum_pair ne,v i j e p,v j i d p.symm] at l;omega
  have r := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sum_comm,
    sum_congr rfl t,← mul_sum] at r
  change 2*parityCount x ≤ (L.card:ℤ)*2+3*N x 22 at r;omega
lemma tieCrown (g : Good x) (t : exactlyPaid x a u) (p : N x 14+parityCount x<35)
    (r : N x 14+(∑ v, residualD x v)<30) (q : N x 14+2*Slack x+2*N x 20+2*N x 22≤52)
    (k : 10+3*N x 22 < 2*parityCount x) : circ x=N x 20 := by
  apply sum_congr rfl;intro i _
  rcases matchCases x i with ⟨m,z⟩|e
  · have := slackSolo z m;have := crown01 x i;have := crownFit g i;omega
  rcases farKind g e with h|h
  · obtain ⟨b,f,l,y⟩ := longPick g (same x i (mate x i)) (by rw [same_size,h];omega)
    obtain ⟨v,hv,m,_⟩ := midActive g b f
    have z := reachTie g hv m (tieLit g t p hv m y) r q
    have d := tieCross g z h (fun s => l (mem_filter.mpr ⟨mem_univ _,s⟩))
    rw [crown,ite_eq_left ⟨h,d⟩,(slack20 g h).2.1]
  have := slack22 g h;have := crown01 x i;have := crownFit g i;omega

theorem crownShadow (g : Good x) (p : N x 14+parityCount x<35)
    (r : N x 14+(∑ v, residualD x v)<30) (q : N x 14+2*Slack x+2*N x 20+2*N x 22≤52)
    (k : 10+3*N x 22 < 2*parityCount x) (s : circ x < N x 20) :
    2*parityCount x ≤ 2*(Lit x+5*(∑ v, zen x v))+3*N x 22 := by
  apply litSingle g;intro a u hu m l
  exact s.ne (tieCrown g (reachTie g hu m l r q) p r q k)

end A25.EvenCase