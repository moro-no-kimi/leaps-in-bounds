import LeapsInBounds.Proofs.A25.FourPair4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 320000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


lemma duoCell (g : Good x) (h : Duo x i j k l) (z : ev x a=1) (u : ℤ) :
    (∑ v ∈ bank x a u, shut x a u v) ≤ (∑ v ∈ (quad i j k l)ᶜ, ev x a*blind x v a)+
      Z x i j a * blockPair x i j+Z x k l a * blockPair x k l := by
  let f (v : I) := if v ∈ bank x a u then shut x a u v else 0
  have w : (∑ v ∈ quad i j k l, f v) ≤ Z x i j a * blockPair x i j+Z x k l a * blockPair x k l := by
    rw [h.sum4];unfold Z;rw [ite_mul,ite_mul,one_mul,zero_mul,one_mul,zero_mul]
    exact add_le_add (blockPairCap g h.e.ge a u) (blockPairCap g h.f.ge a u)
  have y (v : I) (_ : v ∈ (quad i j k l)ᶜ) : f v ≤ ev x a*blind x v a := by
    unfold f shut;split
    · rename_i hv;split
      · rename_i t;rw [blindTip hv t,z];decide
      exact (blindCell x v a).1
    exact (blindCell x v a).1
  have s : ∑ v, f v=∑ v ∈ bank x a u, shut x a u v := by
    unfold f;rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← s,← sum_add_sum_compl (quad i j k l)];have := sum_le_sum y;omega

def needsBank (x : Code 54) (r : ℤ) (L : Finset J) :=
  ∀ a u, ev x a=1 → (u=1 ∨ u= -1) → (bank x a u).card=28 →
    r ≤ (∑ v ∈ bank x a u, shut x a u v)+(if a ∈ L then 1 else 0)

lemma duoBudget (g : Good x) (h : Duo x i j k l) {r : ℤ} {L : Finset J} (cost : needsBank x r L) :
    r*parityCount x ≤ spare x i j k l+5*blockPair x i j+5*blockPair x k l+L.card := by
  have co (a : J) (_ : a ∈ univ) : r*ev x a ≤ (∑ v ∈ (quad i j k l)ᶜ, ev x a*blind x v a)+
      Z x i j a * blockPair x i j+Z x k l a * blockPair x k l+(if a ∈ L then 1 else 0) := by
    rcases classVal x a with z|z
    · have nn (v w : I) : 0 ≤ Z x v w a * blockPair x v w := by
        unfold Z blockPair;split_ifs <;> decide
      have := nn i j;have := nn k l;rw [z,mul_zero];simp only [zero_mul,sum_const_zero];split <;> omega
    obtain ⟨u,hu,m,_⟩ := midActive g a z
    rw [mul_comm,z,one_mul];have t := duoCell g h z u;rw [z] at t;have := cost a u z hu m;omega
  have y := sum_le_sum co
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_comm,← sum_mul,← sum_mul,sizeZ,sizeZ,h.e,h.f,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at y
  rw [show (25:ℤ)-20=5 by decide] at y
  exact y

lemma darkOne (x : Code 54) (a : J) (u : ℤ) (h : ¬lightBank x a u) :
    1 ≤ ∑ v ∈ bank x a u, shut x a u v := by
  unfold lightBank at h;push Not at h;obtain ⟨v,hv,t⟩ := h
  have b := single_le_sum (f:=shut x a u) (fun i _ => shutNN x a u i) hv
  rwa [shutOne t] at b

lemma duoNeeds (g : Good x) (h : Duo x i j k l) :
    let B := N x 14
    let R := ∑ v, residualD x v
    let T := ∑ v, tired x v
    let Y := spare x i j k l+5*blockPair x i j+5*blockPair x k l
    let K := parityCount x
    (B+R<10 → 4*K ≤ Y) ∧ (B+R<20 → 2*K ≤ Y) ∧
    (B+R<30 → B+4*T<52 → K ≤ Y) := by
  have f {r : ℤ} (t : darkNeed x r) : r*parityCount x ≤ spare x i j k l+5*blockPair x i j+5*blockPair x k l := by
    have y : needsBank x r ∅ := by
      intro a u _ hu m;simpa using darkLower g hu m t
    simpa using duoBudget g h y
  dsimp only;refine ⟨fun b => f (.inr (.inr ⟨rfl,b⟩)),fun b => f (.inr (.inl ⟨rfl,b⟩)),?_⟩
  intro b t
  have y : needsBank x 1 ∅ := by
    intro a u _ hu m;simp only [notMem_empty,ite_false,add_zero]
    apply darkOne;intro w;have := dearPrice g hu w m;have := tiredOrder x (bank x a u);omega
  simpa using duoBudget g h y

end A25.EvenCase