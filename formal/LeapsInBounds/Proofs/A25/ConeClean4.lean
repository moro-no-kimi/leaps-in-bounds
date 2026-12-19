import LeapsInBounds.Proofs.A25.ConeZero4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma mildCusp (g : Good x) (p : deg x 18 i=5) (c : deg x 16 i≤2) (b : deg x 14 i=0)
    (u : ∀ j, D x i j<20) : cusp x i ≤ 24*(3-deg x 16 i) := by
  let f (v : I) := E x 18 i v+E x 16 i v
  have e : (∑ v, f v)=5+deg x 16 i := by rw [show (∑ v, f v)=deg x 18 i+deg x 16 i from sum_add_distrib,p]
  have z (v : I) : f v^2=f v := by unfold f E;split_ifs <;> first | decide | omega
  have y (v : I) : f v*dot x i v= -11*E x 18 i v-7*E x 16 i v := by
    rw [dot_dist];unfold f E;split_ifs <;> omega
  have low (a : J) (_ : a ∈ univ) : (7+deg x 16 i)%2 ≤ 4+4*(X x i a*linX x f a)+linX x f a^2 := by
    have eq : linX x f a=vec x (shell x i 18) a+vec x (shell x i 16) a := by
      simp only [linX,f,add_mul,sum_add_distrib,E,ite_mul,one_mul,zero_mul,vec,shell,sum_filter]
    have q : (7+deg x 16 i)%2 ≤ (2*X x i a+linX x f a)^2 := by
      rcases Int.emod_two_eq_zero_or_one (7+deg x 16 i) with t|t
      · rw [t];exact sq_nonneg _
      rw [t];apply sq_ge_one_of_odd;rw [eq]
      have m := vecParity x (shell x i 18) a;have n := vecParity x (shell x i 16) a
      rw [shell_card,p] at m;rw [shell_card] at n;have := Xpm x i a;omega
    nlinarith only [q,Xsq x i a]
  have l := sum_le_sum low
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,linDot,linNorm g,e,sum_congr rfl (fun v _ => z v),e,
    sum_congr rfl (fun v _ => y v),sum_sub_distrib,← mul_sum,← mul_sum] at l
  unfold deg at c p;unfold I at *
  rw [p,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at l
  have lowf (v : Fin 54) : 0 ≤ f v := add_nonneg (eNonneg _ _ _ _) (eNonneg _ _ _ _)
  have h (v : Fin 54) : gap x i v=3*f v ∧ D x i v=18 ∨ gap x i v ≤ 2*f v := by
    by_cases n : i=v
    · subst v;norm_num [gap,f,E,Dself]
    have t : D x i v ≠ 14 := by intro h;have r := degHere x i v;rw [h,b] at r;omega
    have := lengths g i v n;have := u v;unfold gap f E;split_ifs <;> omega
  have k (a d : Fin 54) : gap x i a*gap x a d*gap x i d ≤ 6*(f a*gap x a d*f d) := by
    have z : gap x i a*gap x i d ≤ 6*(f a*f d) ∨ gap x a d=0 := by
      rcases h a with ha|ha <;> rcases h d with hd|hd
      · right;by_cases t : a=d
        · subst d;simp [gap]
        simp [gap,t,starClean g i p a d ha.2 hd.2 t]
      · left;nlinarith only [ha.1,mul_le_mul_of_nonneg_left hd (lowf a),congrArg (fun a1 => a1*gap x i d) ha.1]
      · left;nlinarith only [hd.1,mul_le_mul_of_nonneg_left ha (lowf d),congrArg (fun a1 => a1*gap x i a) hd.1]
      left;nlinarith only [mul_le_mul ha hd (gapNN g i d) (by have := lowf a;omega),mul_nonneg (lowf a) (lowf d)]
    rcases z with z|z
    · nlinarith only [mul_le_mul_of_nonneg_right z (gapNN g a d)]
    simp [z]
  have w := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun d _ => k a d))
  have nn := deg_nn x 16 i;unfold deg at nn l ⊢
  simp only [← mul_sum] at w;unfold cusp cone;unfold cone at l;norm_num at l
  rcases (show (∑ v, E x 16 i v)=0 ∨ (∑ v, E x 16 i v)=1 ∨ (∑ v, E x 16 i v)=2 by omega) with z|z|z <;>
    rw [z] at l ⊢ <;> norm_num at l ⊢ <;> linarith only [l,w]

end A25.EvenCase