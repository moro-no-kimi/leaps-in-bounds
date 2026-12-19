import LeapsInBounds.Proofs.A25.HardEight4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ}

lemma nextStart (g : Good x) (n : N x 18=262) : N x 20=2 ∧ N x 22=0 ∧ S x=N x 14+8 ∧ N x 14 ≤ 24 ∧ ∃ i j, D x i j=20 := by
  have := (flatTotals g).1;have := countEven x 20 (by decide);have := countEven x 22 (by decide)
  have := (middleTotals g).2.1;have h := (middleTotals g).1
  have := (show 0 ≤ N x 20 from sum_nonneg fun i _ => deg_nn x 20 i)
  have := (show 0 ≤ N x 22 from sum_nonneg fun i _ => deg_nn x 22 i)
  have a : N x 20=2 := by omega
  have b : N x 22=0 := by omega
  have y : S x=N x 14+8 := by
    unfold S score; simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    unfold N at *;norm_num;linarith! only [a,b,n,h]
  refine ⟨a,b,y,by have := budget32 g;have := sq_nonneg (parityCount x-11);omega,?_⟩
  obtain ⟨i,j,t|t⟩ := middleEdge g
  · exact ⟨i,j,t⟩
  have l := single_le_sum (f:=deg x 22) (s:=univ) (fun v _ => deg_nn _ _ _) (mem_univ i)
  have d := degHere x i j;rw [t] at d;unfold N at b;omega

lemma nextTotal (g : Good x) (n : N x 18=262) (e : D x i j=20) :
    (2 ≤ deg x 18 i+deg x 18 j ∧ deg x 18 i+deg x 18 j≤5) ∧
    (∑ v ∈ ({i,j} : Finset I)ᶜ, deficit x v)=deg x 18 i+deg x 18 j-2 ∧
    (∑ v, residualD x v) ≤ deg x 18 i+deg x 18 j-2 ∧ (∑ v, tired x v) ≤ deg x 18 i+deg x 18 j := by
  have f : D x j i=20 := by rw [Dsymm,e]
  have ne : i ≠ j := by rintro rfl;rw [Dself] at e;omega
  let T : Finset I := {i,j}
  have u := sum_add_sum_compl T (deficit x);have r := sum_add_sum_compl T (residualD x);have y := sum_add_sum_compl T (tired x)
  have t := sum_nonneg (s:=Tᶜ) fun v _ => defPos4 g v
  have z := sum_le_sum (s:=Tᶜ) fun v _ => residualLe g v
  have p := sum_le_sum (s:=Tᶜ) fun v _ => show tired x v ≤ deficit x v by
    have := cap18 g v;unfold tired deficit;split <;> omega
  rw [deficitSum4,n] at u
  unfold T at *;rw [sum_pair ne] at u r y
  have := (biasedFar g e).1;have := (biasedFar g f).1;have := fiveTips20 g e
  unfold residualD at r;unfold tired at y
  simp only [ite_eq_right (show deg x 18 i≠4 by omega),ite_eq_right (show deg x 18 j≠4 by omega),
    ite_eq_right (show deg x 18 i≠5 by omega),ite_eq_right (show deg x 18 j≠5 by omega)] at r y
  have d : deficit x i=5-deg x 18 i := rfl; have c : deficit x j=5-deg x 18 j := rfl
  unfold residualD at z ⊢;unfold tired at p ⊢;omega


lemma hardPrice (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28) :
    30 ≤ N x 14+(∑ v, residualD x v) ∨ 36 ≤ N x 14+2*(∑ v, tired x v) := by
  have h := midPack g hu l m (sixPay x a u) (midPay x a u) (sixNN x a u) (midNN x a u) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1) (fun _ _ => hardNormal g hu l m)
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have v := sum_le_sum_of_subset_of_nonneg (f:=tired x) (subset_univ (bank x a u)) (fun i _ _ => tiredNN x i)
  have := offBound x a u
  unfold midPay sixPay at h;simp only [sum_add_distrib,← mul_sum] at h;omega

lemma nextDark (g : Good x) (n : N x 18=262) (e : D x i j=20)
    (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) : ¬lightBank x a u := by
  intro l;have := hardPrice g hu l m;have := nextTotal g n e;have := (nextStart g n).2.2.2.1;omega

end A25.EvenCase
