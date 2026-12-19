import LeapsInBounds.Proofs.A25.PatchResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a b : J} {u v : ℤ}

def face (x : Code 54) (a b : J) (u v : ℤ) (i : I) := (1+u*X x i a)*(1+v*X x i b)
def wind (x : Code 54) (a b : J) (u v : ℤ) (i : I) := ∑ j ∈ shell x i 18, face x a b u v j

lemma facePM (x : Code 54) (a : J) (hu : u=1 ∨ u= -1) (i : I) : u*X x i a=1 ∨ u*X x i a= -1 := by
  rcases hu with l|l <;> rcases Xpm x i a with m|m <;> rw [l,m] <;> decide
lemma faceBounds (x : Code 54) (a b : J) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) (i : I) :
    face x a b u v i=0 ∨ face x a b u v i=4 := by
  unfold face;rcases facePM x a hu i with l|l <;> rcases facePM x b hv i with r|r <;> rw [l,r] <;> decide
lemma windBounds (g : Good x) (a b : J) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) (i : I) :
    0 ≤ wind x a b u v i ∧ wind x a b u v i ≤ 20 := by
  constructor
  · exact sum_nonneg fun j _ => by have := faceBounds x a b hu hv j;omega
  have l := sum_le_sum (s:=shell x i 18) (fun j _ => show face x a b u v j ≤ 4 by have := faceBounds x a b hu hv j;omega)
  rw [sum_const,nsmul_eq_mul,shell_card] at l;unfold wind;have := cap18 g i;omega

lemma faceAgree (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) (w : face x a b u v i ≠ 0) :
    u*X x i a=1 ∧ v*X x i b=1 := by
  unfold face at w;rcases facePM x a hu i with l|l <;> rcases facePM x b hv i with r|r <;> rw [l,r] at w ⊢ <;> norm_num at *
lemma faceSame (hu : u=1 ∨ u= -1) (l : u*X x i a=1) (r : u*X x j a=1) : a ∈ same x i j := by
  simp only [same,mem_filter,mem_univ,true_and];unfold X at l r
  rcases hu with rfl|rfl <;> cases w : x i a <;> cases z : x j a <;> rw [w] at l <;> rw [z] at r <;> contradiction

/-- An 18-star sends at most one tip back into the root's two-coordinate cell. -/
theorem faceReturn (g : Good x) (ne : a ≠ b) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1)
    (w : face x a b u v i ≠ 0) : wind x a b u v i ≤ 4 := by
  obtain ⟨l,r⟩ := faceAgree hu hv w
  have hit (j : I) (z : face x a b u v j ≠ 0) : a ∈ same x i j ∧ b ∈ same x i j := by
    obtain ⟨s,t⟩ := faceAgree hu hv z;exact ⟨faceSame hu l s,faceSame hv r t⟩
  unfold wind
  by_cases q : ∃ j ∈ shell x i 18, face x a b u v j ≠ 0
  · obtain ⟨j,e,t⟩ := q
    rw [sum_eq_single_of_mem j e]
    · have := faceBounds x a b hu hv j;omega
    intro k f y;by_contra z
    have h := same_meet x i j k
    rw [(mem_filter.mp e).2,(mem_filter.mp f).2] at h
    have := (g j k y.symm).1
    have sub : ({a,b} : Finset J) ⊆ same x i j ∩ same x i k := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_inter];exact ⟨⟨(hit j t).1,(hit k z).1⟩,⟨(hit j t).2,(hit k z).2⟩⟩
    have c := card_le_card sub;rw [card_pair ne] at c;omega
  push Not at q;rw [sum_eq_zero q];decide

end A25.EvenCase