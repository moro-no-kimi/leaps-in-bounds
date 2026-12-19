import LeapsInBounds.Proofs.A25.ShadowResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def blend (x : Code 54) (i j v : I) :=
  (if v ∈ both x i j 18 then (2:ℤ) else 0)+(if v ∈ both x i j 16 then 1 else 0)

lemma blendCone (g : Good x) (e : D x i j = 20) (d : deg x 18 i + deg x 18 j = 4)
    (c : deg x 16 i + deg x 16 j = 8) : cone x (blend x i j) ≤ 2 := by
  let S := both x i j 18; let T := both x i j 16
  have a : (S.card:ℤ)=4 := (cardBoth x i j e.ge _ (by decide)).trans d
  have b : (T.card:ℤ)=8 := (cardBoth x i j e.ge _ (by decide)).trans c
  have dis : Disjoint S T := by
    apply disjoint_left.mpr; intro v hv hv'
    have := inBoth.mp hv; have := inBoth.mp hv'; have := perimeter x i j v; omega
  let L (z : J) := 6*U x i j z + 2*vec x S z + vec x T z
  let f := blend x i j
  have mass : (∑ v, f v)=16 := by
    simp only [f,blend,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    unfold S T at *;omega
  have sqr : (∑ v, f v^2)=24 := by
    have r (v : I) : f v^2=(if v ∈ S then (4:ℤ) else 0)+(if v ∈ T then 1 else 0) := by
      change ((if v ∈ S then (2:ℤ) else 0)+(if v ∈ T then 1 else 0))^2=_
      have hh : v ∈ S → v ∈ T → False := fun l m => disjoint_left.mp dis l m
      split_ifs <;> first | decide | tauto
    simp only [r,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,a,b];decide
  have sig (z : J) : linX x f z=2*vec x S z+vec x T z := by
    simp only [linX,f,blend,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
      ← mul_sum];rfl
  have id (z : J) : L z^2=36*U x i j z^2+24*(U x i j z*vec x S z)+12*(U x i j z*vec x T z)+linX x f z^2 := by
    rw [sig];unfold L;ring
  have us := Uvec g e.ge (r:=18) (by decide) (Subset.refl S)
  have ut := Uvec g e.ge (r:=16) (by decide) (Subset.refl T)
  rw [a] at us;rw [b] at ut
  have norm : (∑ z, L z ^ 2)+4*cone x f ≤ 16 := by
    simp only [id,sum_add_distrib,← mul_sum,U2,e,linNorm g,mass,sqr];linarith only [us,ut]
  have low (z : J) : 0 ≤ 2*(X x i z * L z)+L z ^ 2 := by
    have u : 1 ≤ (X x i z+L z)^2 := by
      apply sq_ge_one_of_odd; have := vecParity x T z; unfold L; have := Xpm x i z; omega
    rw [add_sq,Xsq] at u; linarith
  have l := sum_nonneg (s:=univ) (fun z _ => low z)
  rw [sum_add_distrib,← mul_sum] at l
  have p := bothRow g e 18 (.inr rfl); have q := bothRow g e 16 (.inl rfl)
  have u : ∑ z, X x i z * U x i j z = 10 := by
    simp only [U,mul_add,sum_add_distrib]; change dot x i i + dot x i j = _; rw [dot_dist,dot_dist,Dself,e]; decide
  have h : (∑ z, X x i z*L z) = 6*10+2*(∑ v ∈ S, dot x i v)+∑ v ∈ T, dot x i v := by
    simp only [L,mul_add,mul_left_comm (X x i _) (6:ℤ),mul_left_comm (X x i _) (2:ℤ),sum_add_distrib,← mul_sum,u,rowVec]
  simp only [S,T] at a b h; rw [a] at p; rw [b] at q; have y := fourBalance g e d c;unfold f at norm;linarith only [p,q,h,l,norm,y]



end A25.EvenCase