import LeapsInBounds.Proofs.A25.ZeroCover4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

noncomputable def flow22 (x : Code 54) (a : J) (u : ℤ) (i : I) :=
  2*shield x i a+u*(deg x 22 i*X x i a+deg x 22 (mate x i)*X x (mate x i) a)
lemma flowPos (g : Good x) (q : Slack x=0) (hu : u=1 ∨ u= -1) (i : I) (a : J) : 0 ≤ flow22 x a u i := by
  unfold flow22
  rcases matchCases x i with ⟨r,z⟩|e
  · rw [r,(slackSolo z r).2.2];simp;have := shieldNN x i a;omega
  have f := zeroKind g q e;have ne : mate x i ≠ i := by intro b;rw [b,Dself] at f;omega
  rw [(slack22 g f).2.2,(slack22 g (show D x (mate x i) i=22 by rw [Dsymm,f])).2.2,
    shield,ite_eq_right ne,ite_eq_left f,sameBit]
  rcases hu with rfl|rfl <;> rcases Xpm x i a with h|h <;> rcases Xpm x (mate x i) a with t|t <;> rw [h,t] <;> decide
lemma flowBoth (g : Good x) (e : D x i j=22) (hi : i∈bank x a u) (hj : j∈bank x a u) (b : ℤ) :
    flow22 x a b i=2+b*(u+u) := by
  have ne : j≠i := by intro y;rw [y,Dself] at e;omega
  rw [flow22,shield,matchEq g (show 20≤D x i j by omega),ite_eq_right ne,ite_eq_left e,Z,
    ite_eq_left (sameSide hi hj),(slack22 g e).2.2,(slack22 g (show D x j i=22 by rw [Dsymm,e])).2.2,
    onBank.mp hi,onBank.mp hj];ring
lemma flowSite (g : Good x) (q : Slack x=0) (a : J) (hu : u=1 ∨ u= -1) :
    2*ev x a+u*s x a ≤ (∑ i, shield x i a)+u*(∑ i, deg x 22 i*X x i a) := by
  have z : 2*(2*ev x a+u*s x a) ≤ ∑ i, flow22 x a u i := by
    rcases classVal x a with r|r
    · have y : s x a=0 := by have := s_eq x a;have := flatCol g a;unfold ev at r;norm_num at *;omega
      rw [r,y];simpa using sum_nonneg (s:=univ) fun i _ => flowPos g q hu i a
    obtain ⟨v,h,m,_⟩ := midActive g a r
    obtain ⟨i,j,e,b,c⟩ := zeroMajor g q h m
    have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
    have y := sum_le_sum_of_subset_of_nonneg (f:=flow22 x a u) (subset_univ {i,j}) (fun k _ _ => flowPos g q hu k a)
    rw [sum_pair ne,flowBoth g e b c,flowBoth g (show D x j i=22 by rw [Dsymm,e]) c b] at y
    have w := bankSize x a h;rw [m] at w
    rcases h with rfl|rfl <;> rcases hu with rfl|rfl <;> norm_num at * <;> omega
  unfold flow22 at z
  rw [sum_add_distrib,← mul_sum,← mul_sum,pairSum g (fun i => deg x 22 i*X x i a)] at z
  linarith only [z]
noncomputable def marked22 (x : Code 54) := univ.filter fun i => deg x 22 i=1
lemma markSum (g : Good x) (f : I → ℤ) : ∑ i ∈ marked22 x, f i=∑ i, deg x 22 i*f i := by
  unfold marked22;rw [sum_filter];apply sum_congr rfl;intro i _
  rcases matchCases x i with ⟨m,z⟩|e
  · simp [(slackSolo z m).2.2]
  rcases farKind g e with h|h
  · simp [(slack20 g h).2.2]
  simp [(slack22 g h).2.2]
lemma markSize (g : Good x) : ((marked22 x).card:ℤ)=N x 22 := by
  simpa [N] using markSum g (fun _ => 1)

end A25.EvenCase
