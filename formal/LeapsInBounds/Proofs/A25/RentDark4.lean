import LeapsInBounds.Proofs.A25.RentCross4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma visorAgree (g : Good x) (l : D x i (mate x i)=22) (y : x i a=x (mate x i) a) :
    2 ≤ ∑ v, visor x 1 v a := by
  have rev : D x (mate x i) (mate x (mate x i))=22 := by rw [invM g,Dsymm,l]
  have r := visorLong g rev (a:=a) (by rw [invM g];exact y.symm) 1
  have w := visorLong g l y 1
  have n : i≠mate x i := by intro z;rw [← z,Dself] at l;omega
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun v => visor x 1 v a) (subset_univ {i,mate x i}) (fun v _ _ => visorNN x (by decide) v a)
  rw [sum_pair n] at z;omega
lemma rentSingle (g : Good x) (n : 0 < N x 22) (p : N x 14+(∑ v, residualD x v)<34)
    (q : N x 14+2*Slack x+2*N x 20+2*N x 22<54) :
    2*parityCount x ≤ 2*((∑ v, rays x v)+5*(∑ v, zen x v))+3*N x 22 := by
  have l (a : J) (_ : a ∈ univ) : 2*ev x a ≤ ∑ v, visor x 1 v a := by
    rcases classVal x a with z|z
    · rw [z,mul_zero];exact sum_nonneg fun v _ => visorNN x (by decide) v a
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    rw [z,mul_one]
    by_cases h : lightBank x a u
    · obtain ⟨i,j,e⟩ := hasD x 22 n
      have r := matchEq g (show 20 ≤ D x i j by omega)
      have y : x i a=x j a := by by_contra f;have := longStrict g e hu m h f;omega
      rw [← r] at y e
      exact visorAgree g e y
    exact visorDark g hu m h
  have h := sum_le_sum l;rw [← mul_sum,visorTotal g] at h;exact h

end A25.EvenCase
