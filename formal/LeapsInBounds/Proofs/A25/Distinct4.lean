import LeapsInBounds.Proofs.A25.Unit4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


def mark14 (x : Code 54) (i j v : I) : ℤ := if D x i v=14 ∨ D x j v=14 then 1 else 0
lemma distinct22 (g : Good x) (e : D x i j = 22) : 4 ≤ ∑ v, mark14 x i j v := by
  let S := same x i j
  have c : S.card = 3 := by have := same_card x i j; unfold S; omega
  let T (b : J) := univ.filter fun v => ∀ a ∈ S, (x i a ≠ x v a ↔ a = b)
  have small (b : J) (_ : b ∈ S) : ((T b).card:ℤ) ≤ 12 := by
    apply bucket g S c
    intro a ha v hv w hw
    have u := (mem_filter.mp hv).2 a ha; have p := (mem_filter.mp hw).2 a ha
    cases h : x i a <;> cases l : x v a <;> cases r : x w a <;> simp_all
  have z := sum_le_sum small
  rw [sum_const,c,nsmul_eq_mul] at z
  let F (b : J) (v : I) : ℤ := if v ∈ T b then 1 else 0
  have row (v : I) : (1:ℤ) ≤ (if v=i then 1 else 0)+(if v=j then 1 else 0)+
      mark14 x i j v + E x 16 i v + E x 16 j v + ∑ b ∈ S, F b v := by
    have nn : 0 ≤ ∑ b ∈ S, F b v := by apply sum_nonneg; intro b _; unfold F; split <;> decide
    by_cases a : v=i ∨ v=j ∨ D x i v = 14 ∨ D x j v = 14 ∨ D x i v = 16 ∨ D x j v = 16
    · have tm : 0 ≤ mark14 x i j v := by unfold mark14;split <;> decide
      have ra : D x i v=14 ∨ D x j v=14 → mark14 x i j v=1 := fun h => ite_eq_left h
      by_cases u : D x i v=14 ∨ D x j v=14
      · rw [ra u];unfold E;split_ifs <;> omega
      have b : v=i ∨ v=j ∨ D x i v=16 ∨ D x j v=16 := by tauto
      unfold E;rcases b with b|b|b|b <;> rw [ite_eq_left b] <;> split_ifs <;> omega
    have p := perimeter x i j v; have := lengths g i v (by tauto); have := lengths g j v (by tauto)
    have dv : D x i v = 12 ∧ D x j v = 12 := by omega
    have f : (S.filter fun b => x i b ≠ x v b).card = 1 := by
      have id := edge_identity x i j v
      have be (a b : Bool) : bit (a ^^ b) = if a ≠ b then 1 else 0 := by cases a <;> cases b <;> decide
      simp only [be,sum_boole] at id; unfold S; omega
    obtain ⟨b,hb⟩ := card_eq_one.mp f
    have bb : b ∈ S := (mem_filter.mp (show b ∈ S.filter (fun k => x i k ≠ x v k) by rw [hb]; simp)).1
    have vb : v ∈ T b := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩; intro k hk
      have t := mem_filter (s:=S) (p:=fun k => x i k ≠ x v k) (a:=k)
      rw [hb,mem_singleton] at t; simpa [hk] using t.symm
    have q := single_le_sum (f:=fun k => F k v) (fun k _ => by unfold F; split <;> decide) bb
    rw [show F b v = 1 by simp [F,vb]] at q
    unfold mark14 E; split_ifs <;> simp only [not_or] at * <;> omega
  have h := sum_le_sum (s:=univ) (fun v _ => row v)
  have ff : ∑ v, ∑ b ∈ S, F b v = ∑ b ∈ S, ((T b).card:ℤ) := by
    rw [sum_comm]; simp [F]
  simp only [sum_add_distrib,ff,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have := edge22 g e; unfold deg at *; unfold I at *; omega

def waste (x : Code 54) (i : I) := 3*score x i-deficit x i
noncomputable def jointWaste (x : Code 54) (i : I) := waste x i+waste x (mate x i)
lemma wasteSum (g : Good x) : (∑ i, jointWaste x i)=2*(3*S x-(270-N x 18)) := by
  unfold jointWaste;rw [pairSum g];simp only [waste,deficit,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];unfold N S;ring
lemma wasteCases (g : Good x) (s : 28 ≤ S x) (i : I) :
    (6 ≤ jointWaste x i) ∨ (D x i (mate x i)=22 ∧ 2 ≤ jointWaste x i) ∨
    jointWaste x i=3*(deg x 14 i+deg x 14 (mate x i)) := by
  unfold jointWaste waste
  rcases matchCases x i with ⟨r,z⟩|e
  · rw [r,solo x z];have := cap18 g i;have := deg_nn x 14 i;unfold deficit;omega
  generalize hx : mate x i=j at *
  have n : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := isoInfo g e;have b := isoInfo g (i:=j) (j:=i) (by rw [Dsymm];exact e);rw [Dsymm x j i] at b
  have := deg_nn x 14 i;have := deg_nn x 14 j;unfold deficit
  have l := supportPay g e
  rcases (show D x i j=20 ∨ D x i j=22 ∨ D x i j=24 by have := lengths g i j n;omega) with u|u|u
  · have := a.1 u;have := b.1 u;have := edge20 g u;have := sharp20 g u;omega
  · have := a.2.1 u;have := b.2.1 u;have := cost22 g u;omega
  have t := pairProjection x i j 4;rw [u] at t;have := (columns54 g).1;have ts := scoreEq g;norm_num at ts
  have := a.2.2 u;have := b.2.2 u;omega

end A25.EvenCase