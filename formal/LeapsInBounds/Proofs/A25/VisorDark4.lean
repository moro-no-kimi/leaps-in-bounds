import LeapsInBounds.Proofs.A25.Visor4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma visorDark (g : Good x) (hu : u=1 ∨ u= -1) (m : (bank x a u).card=28) (d : ¬lightBank x a u) :
    2 ≤ ∑ v, visor x 1 v a := by
  unfold lightBank at d;push Not at d;obtain ⟨i,hi,h⟩ := d
  have t := single_le_sum (f:=fun v => visor x 1 v a) (fun v _ => visorNN x (by decide) v a) (mem_univ i)
  rcases matchCases x i with ⟨z,_⟩|e
  · exact (visorSolo g hu m hi h z 1).trans t
  rcases farKind g e with l|l
  · exact (visorShort g l hi h 1).trans t
  have y := (blockedPair g e hi h).2
  have rev : D x (mate x i) (mate x (mate x i))=22 := by rw [invM g,Dsymm,l]
  have r := visorLong g rev (a:=a) (by rw [invM g];exact y.symm) 1
  have w := visorLong g l y 1
  have n : i≠mate x i := by intro z;rw [← z,Dself] at l;omega
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun v => visor x 1 v a) (subset_univ {i,mate x i}) (fun v _ _ => visorNN x (by decide) v a)
  rw [sum_pair n] at z;omega
lemma visorMulti (g : Good x) {t : ℤ} (p : darkNeed x t) :
    2*t*parityCount x ≤ 2*((∑ v, rays x v)+5*(∑ v, zen x v))+6*N x 22 := by
  have l (a : J) (_ : a ∈ univ) : 2*t*ev x a ≤ ∑ v, visor x 2 v a := by
    rcases classVal x a with z|z
    · rw [z,mul_zero];exact sum_nonneg fun v _ => visorNN x (by decide) v a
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
    rw [← mul_sum] at y;have := darkLower g hu m p;rw [z,mul_one];omega
  have h := sum_le_sum l;rw [← mul_sum,visorTotal g] at h;exact h
lemma visorSingle (g : Good x) (p : N x 14+(∑ v, residualD x v)<30)
    (q : N x 14+2*Slack x+2*N x 20+2*N x 22<52) :
    2*parityCount x ≤ 2*((∑ v, rays x v)+5*(∑ v, zen x v))+3*N x 22 := by
  have l (a : J) (_ : a ∈ univ) : 2*ev x a ≤ ∑ v, visor x 1 v a := by
    rcases classVal x a with z|z
    · rw [z,mul_zero];exact sum_nonneg fun v _ => visorNN x (by decide) v a
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    rw [z,mul_one];apply visorDark g hu m;intro h;have := cornerLight g hu m h;omega
  have h := sum_le_sum l;rw [← mul_sum,visorTotal g] at h;exact h

end A25.EvenCase