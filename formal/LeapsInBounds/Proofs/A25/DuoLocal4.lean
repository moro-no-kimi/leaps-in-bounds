import LeapsInBounds.Proofs.A25.DuoBill4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


lemma sameSide (h : i ∈ bank x a u) (z : j ∈ bank x a u) : x i a=x j a := by
  have r := (onBank.mp h).trans (onBank.mp z).symm
  unfold X at r;cases h1 : x i a <;> cases h2 : x j a <;> simp [h1,h2,sg,bit] at r ⊢

lemma duoSmall (g : Good x) (h : Duo x i j k l)
    (d : N x 14+(∑ v, residualD x v)<30) (t : N x 14+4*(∑ v, tired x v)<56) :
    parityCount x ≤ spare x i j k l+5*blockPair x i j+5*blockPair x k l+3 := by
  let L := same x i j ∩ same x i k
  have w : needsBank x 1 L := by
    intro a u _ hu m
    by_cases c : a ∈ L
    · rw [ite_eq_left c];have := sum_nonneg (s:=bank x a u) fun v _ => shutNN x a u v;omega
    rw [ite_eq_right c,add_zero];apply darkOne;intro b
    have z := (dearPrice g hu b m).resolve_left (by omega)
    have allIn (v w : I) (e : D x v w=20) : v ∈ bank x a u := by
      by_contra y;have := tiredOut g e.ge y;omega
    have i0 := allIn i j h.e;have j0 := allIn j i (by rw [Dsymm,h.e]);have k0 := allIn k l h.f
    exact c (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sameSide i0 j0⟩,mem_filter.mpr ⟨mem_univ _,sameSide i0 k0⟩⟩)
  have r := duoBudget g h w;unfold L at r
  have := same_meet x i j k;have := g i k h.ki.symm;have := g j k h.kj.symm;have := h.e;omega

lemma duoCross (g : Good x) (h : Duo x i j k l) (b : deg x 18 i+deg x 18 j=5)
    (d : N x 14+(∑ v, residualD x v)<34) (t : N x 14+4*(∑ v, tired x v)<56) :
    parityCount x ≤ spare x i j k l+5*blockPair x i j+5*blockPair x k l+5 := by
  have w : needsBank x 1 (same x i j) := by
    intro a u _ hu m
    by_cases c : x i a=x j a
    · rw [ite_eq_left (show a ∈ same x i j from mem_filter.mpr ⟨mem_univ _,c⟩)]
      have := sum_nonneg (s:=bank x a u) fun v _ => shutNN x a u v;omega
    have v : ¬lightBank x a u := by intro y;have := localCrossPrice g h.e b hu m y c;omega
    have := darkOne _ _ _ v;split <;> omega
  have r := duoBudget g h w;rw [same_size,h.e] at r;omega

end A25.EvenCase
