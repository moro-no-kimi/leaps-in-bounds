import LeapsInBounds.Proofs.A25.SliceGram4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def open22 (x : Code 54) (i j : I) := univ.filter fun v => i≠v ∧ j≠v ∧ D x i v≠14 ∧ D x j v≠14
lemma openSize (x : Code 54) (i j : I) :
    52 ≤ ((open22 x i j).card:ℤ)+deg x 14 i+deg x 14 j := by
  have l (v : I) : (1:ℤ) ≤ (if i=v then 1 else 0)+(if j=v then 1 else 0)+
      (if v ∈ open22 x i j then 1 else 0)+E x 14 i v+E x 14 j v := by
    simp only [open22,mem_filter,mem_univ,true_and,E];split_ifs <;> first | decide | tauto
  have t := sum_le_sum (s:=univ) fun v _ => l v
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sum_ite_eq,
    mem_univ,ite_true,sum_boole,filter_mem_eq_inter,univ_inter] at t
  unfold deg I at *;omega
lemma openParity (g : Good x) (e : D x i j=22) (v : I) (hv : v ∈ open22 x i j) :
    (∑ a ∈ same x i j, bit (x i a ^^ x v a))%2=1 := by
  obtain ⟨h,p,z,l⟩ := (mem_filter.mp hv).2
  have := lengths g i v h;have := lengths g j v p;have := perimeter x i j v;have := edge_identity x i j v;omega
lemma openSection (g : Good x) (e : D x i j=22) (v : I) (hv : v ∈ open22 x i j) (w : I) (hw : w ∈ open22 x i j) :
    sectionDot x (same x i j) v w=3 ∨ sectionDot x (same x i j) v w= -1 := by
  let S := same x i j
  have sz : (S.card:ℤ)=3 := by have := same_size x i j;unfold S;omega
  have f (a : J) : X x v a*X x w a=1-2*bit (x i a ^^ x v a)-2*bit (x i a ^^ x w a)+
      4*(bit (x i a ^^ x v a)*bit (x i a ^^ x w a)) := by
    unfold X;cases x i a <;> cases x v a <;> cases x w a <;> decide
  have h := openParity g e v hv;have p := openParity g e w hw
  have u (a : J) : -1 ≤ X x v a*X x w a ∧ X x v a*X x w a ≤ 1 := by
    rcases Xpm x v a with y|y <;> rw [y] <;> have := Xpm x w a <;> omega
  have l := sum_le_sum (s:=S) fun a _ => (u a).1;have r := sum_le_sum (s:=S) fun a _ => (u a).2
  have t := sum_congr (s₁:=S) rfl fun a _ => f a
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz] at t l r
  unfold S at *;unfold sectionDot;omega
lemma openFull (g : Good x) (e : D x i j=22) (b : deg x 14 i+deg x 14 j≤4) :
    ((open22 x i j).card:ℤ)=48 ∧ ∀ a, vec x (open22 x i j) a=0 := by
  have n : 48 ≤ ((open22 x i j).card:ℤ) := by have := openSize x i j;omega
  have y := sectionCap g _ _ (by have := same_card x i j;omega) (openSection g e)
  have u : 0 ≤ ∑ a ∈ same x i j, vec x (open22 x i j) a^2 := sum_nonneg fun _ _ => sq_nonneg _
  have l : 0 ≤ ∑ a, vec x (open22 x i j) a^2 := sum_nonneg fun _ _ => sq_nonneg _
  have k : ((open22 x i j).card:ℤ)=48 := by nlinarith only [l,u,n,y]
  rw [k] at y;refine ⟨k,fun a => ?_⟩
  have t := single_le_sum (s:=univ) (f:=fun v => vec x (open22 x i j) v^2) (fun v _ => sq_nonneg _) (mem_univ a)
  nlinarith only [t,y,u]

end A25.EvenCase