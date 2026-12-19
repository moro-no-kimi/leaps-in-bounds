import LeapsInBounds.Proofs.A25.MildJoint4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma slimRow (g : Good x) (a : J) (u : ℤ) (i : I) :
    blueCut x a u i+blueCut x a u (mate x i) ≤
      8*residualD x i+4*loose x i+4*deg x 20 i+4*deg x 22 i := by
  rcases matchCases x i with ⟨r,z⟩|e
  · obtain ⟨_,a0,c0⟩ := slackSolo z r;have d := cap18 g i
    rw [a0,c0]
    simp only [blueCut,blueFee,loose,r,Dself,ite_true]
    rw [ite_eq_right (by omega : ¬ (20 ≤ (0:ℤ) ∧ i ∈ bank x a u))]
    unfold deficit residualD tired;split_ifs <;> omega
  have y : blueCut x a u i+blueCut x a u (mate x i) ≤ 4 := by
    have f : 20 ≤ D x (mate x i) i := by rw [Dsymm];exact e
    simp only [blueCut,blueFee,invM g,e,f,true_and,(farTired g e).2,(farTired g f).2]
    split_ifs <;> omega
  have := residualNN x i;have := looseNN g i
  rcases farKind g e with t|t
  · have := slack20 g t;omega
  have := slack22 g t;omega
lemma slimTotal (g : Good x) (a : J) (u : ℤ) :
    (∑ i ∈ bank x a u, bluePay x a u i) ≤ N x 14+4*(∑ i, residualD x i)+2*Loose x+2*N x 20+2*N x 22 := by
  have y := sum_le_sum (s:=univ) fun v _ => slimRow g a u v
  rw [pairSum g,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at y
  have t : (∑ i, blueCut x a u i)=(∑ i ∈ bank x a u, blueFee x a u i) := by
    unfold blueCut;rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [t] at y
  have q := offBound x a u
  change 2*(∑ i ∈ bank x a u, blueFee x a u i) ≤ 8*(∑ i, residualD x i)+4*Loose x+4*N x 20+4*N x 22 at y
  unfold bluePay;rw [sum_add_distrib];omega
theorem slimLight (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (l : lightBank x a u) :
    30 ≤ N x 14+(∑ i, residualD x i) ∨
    52 ≤ N x 14+4*(∑ i, residualD x i)+2*Loose x+2*N x 20+2*N x 22 := by
  have h := dearPack g hu l m (sixPay x a u) (bluePay x a u) (sixNN x a u) (fun i => (bluePos g a u i).2.2.1) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1) (fun _ _ => blueNormal g hu l m)
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have z := offBound x a u;have := slimTotal g a u
  unfold sixPay at h;rw [sum_add_distrib] at h;omega
lemma slimChoice (g : Good x) (s : Slack x ≤ 6) :
    30 ≤ N x 14+(∑ i, residualD x i) ∨
    52 ≤ N x 14+4*(∑ i, residualD x i)+2*Loose x+2*N x 20+2*N x 22 ∨
    (2*parityCount x ≤ 12+3*N x 22 ∧ (N x 14+parityCount x<35 → 2*parityCount x ≤ 10+3*N x 22)) := by
  by_cases l : ∀ a u, (u=1 ∨ u= -1) → (bank x a u).card=28 → ¬lightBank x a u
  · have := litSingle g l;have := zenBound g s
    have y : Lit x ≤ ∑ i, rays x i := by
      apply sum_le_sum;intro i hi;apply sum_le_sum;intro a ha
      rcases classVal x a with p|p <;> rw [p] <;> have := rayNN x i a <;> omega
    omega
  push Not at l;obtain ⟨a,u,h,b,y⟩ := l;have := slimLight g h b y;omega

end A25.EvenCase