import LeapsInBounds.Proofs.A25.DuoBare4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}


def shareSite (x : Code 54) (i j : I) (a : J) : ℤ := if pref x i a=1 ∧ pref x j a=1 then 1 else 0
lemma shareCell (g : Good x) (i j : I) (a : J) :
    8*shareSite x i j a ≤ 4*Z x i j a+(X x i a*s x a+X x j a*s x a) := by
  rw [sameBit];unfold shareSite pref
  rcases Xpm x i a with hi|hi <;> rcases Xpm x j a with hj|hj <;>
    rcases flatCol g a with v|v|v <;> rw [hi,hj,v] <;> norm_num
lemma shareBound (g : Good x) (i j : I) :
    8*(∑ a, shareSite x i j a) ≤ 4*(25-D x i j)+(H x i+H x j) := by
  have t := sum_le_sum (s:=univ) fun a _ => shareCell g i j a
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sizeZ] at t;exact t
lemma duoShare (g : Good x) (n : 256 ≤ N x 18) (h : Duo x i j k l) : (∑ a, shareSite x i j a) ≤ 4 := by
  have t := shareBound g i j;rw [h.e] at t
  have v := (isoInfo g h.e.ge).1 h.e
  have w := (isoInfo g (i:=j) (j:=i) (by rw [Dsymm,h.e])).1 (by rw [Dsymm,h.e]);norm_num at v w
  have d := (duoTop g n h).2.2.2.2.1
  have := duoBare g n h;have := flatSum g i j;have := h.e
  have z : H x i+H x j ≤ 16 := by omega
  omega

theorem no256 (g : Good x) (n : 256 ≤ N x 18) : False := by
  obtain ⟨i,j,k,l,h⟩ := getDuo g n
  have z (a : J) (_ : a ∈ univ) : ev x a ≤ shareSite x i j a+shareSite x k l a := by
    rcases classVal x a with t|t
    · unfold shareSite;split_ifs <;> omega
    obtain ⟨u,hu,m,p⟩ := midActive g a t
    rcases duoCover g n h t hu m with ⟨b,c⟩|⟨b,c⟩
    · unfold shareSite;rw [ite_eq_left (And.intro ((p _).mp b) ((p _).mp c))];split <;> omega
    unfold shareSite;rw [ite_eq_left (And.intro ((p _).mp b) ((p _).mp c))];split <;> omega
  have y := sum_le_sum z;rw [sum_add_distrib] at y
  have d := (duoTop g n h).2.1;unfold parityCount at d
  have := duoShare g n h;have := duoShare g n h.rev;omega

theorem cap254 (g : Good x) : N x 18 ≤ 254 := by
  have := countEven x 18 (by decide);have z : ¬256 ≤ N x 18 := no256 g;omega

end A25.EvenCase