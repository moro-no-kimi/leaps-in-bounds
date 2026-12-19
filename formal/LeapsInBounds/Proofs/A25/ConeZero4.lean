import LeapsInBounds.Proofs.A25.DoubleCone4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


lemma cleanCusp (g : Good x) (p : deg x 18 i=5) (c : deg x 16 i=3) (b : deg x 14 i=0)
    (u : ∀ j, D x i j<20) : cusp x i ≤ 0 := by
  let f (v : I) := E x 18 i v+E x 16 i v
  have e : (∑ v, f v)=8 := by rw [show (∑ v, f v)=deg x 18 i+deg x 16 i from sum_add_distrib,p,c];decide
  have z (v : I) : f v^2=f v := by unfold f E;split_ifs <;> first | decide | omega
  have y (v : I) : f v*dot x i v= -11*E x 18 i v-7*E x 16 i v := by
    rw [dot_dist];unfold f E;split_ifs <;> omega
  have low (a : J) (_ : a ∈ univ) : 1 ≤ 9+6*(X x i a*linX x f a)+linX x f a^2 := by
    have eq : linX x f a=vec x (shell x i 18) a+vec x (shell x i 16) a := by
      simp only [linX,f,add_mul,sum_add_distrib,E,ite_mul,one_mul,zero_mul,vec,shell,sum_filter]
    have q : 1 ≤ (3*X x i a+linX x f a)^2 := by
      apply sq_ge_one_of_odd;rw [eq]
      have m := vecParity x (shell x i 18) a;have n := vecParity x (shell x i 16) a
      rw [shell_card,p] at m;rw [shell_card,c] at n;have := Xpm x i a;omega
    nlinarith only [q,Xsq x i a]
  have l := sum_le_sum low
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,linDot,linNorm g,e,sum_congr rfl (fun v _ => z v),e,
    sum_congr rfl (fun v _ => y v),sum_sub_distrib,← mul_sum,← mul_sum] at l
  unfold deg at c p;unfold I at *
  rw [p,c,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at l
  have h (v : Fin 54) : gap x i v ≤ 3*f v := by
    by_cases n : i=v
    · subst v;norm_num [gap,f,E,Dself]
    have t : D x i v ≠ 14 := by intro h;have r := degHere x i v;rw [h,b] at r;omega
    have := lengths g i v n;have := u v;unfold gap f E;split_ifs <;> omega
  have k (a d : Fin 54) : gap x i a*gap x a d*gap x i d ≤ 9*(f a*gap x a d*f d) := by
    have hh : 0 ≤ 3*f a := (gapNN g _ _).trans (h a)
    have t := mul_le_mul (h a) (h d) (gapNN g i d) hh
    nlinarith only [mul_le_mul_of_nonneg_right t (gapNN g a d)]
  have w := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun d _ => k a d))
  simp only [← mul_sum] at w;unfold cusp cone;unfold cone at l;norm_num at l;linarith only [w,l]

end A25.EvenCase
