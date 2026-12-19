import LeapsInBounds.Proofs.A25.QuietSnags4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

def sectionDot (x : Code 54) (S : Finset J) (u v : I) := ∑ a ∈ S, X x u a * X x v a
lemma sectionMass (x : Code 54) (S : Finset J) (T : Finset I) :
    (∑ v ∈ T, ∑ w ∈ T, sectionDot x S v w) = ∑ a ∈ S, vec x T a^2 := by
  simp only [sectionDot,vec,sq,sum_mul_sum];rw [sum_comm (s:=S) (t:=T)];apply sum_congr rfl;intro v _;rw [sum_comm]
lemma sectionMix (x : Code 54) (S L : Finset J) (T : Finset I) :
    0 ≤ ∑ v ∈ T, ∑ w ∈ T, sectionDot x S v w*sectionDot x L v w := by
  let F (v : I) (a b : J) := X x v a*X x v b
  have e (v w : I) : sectionDot x S v w*sectionDot x L v w=∑ a ∈ S, ∑ b ∈ L, F v a b*F w a b := by
    unfold sectionDot F;rw [sum_mul_sum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
  have y : (∑ v ∈ T, ∑ w ∈ T, sectionDot x S v w*sectionDot x L v w) =
      ∑ a ∈ S, ∑ b ∈ L, (∑ v ∈ T, F v a b)^2 := by
    simp only [e,sq,sum_mul_sum]
    have e1 (v : I) : (∑ w ∈ T, ∑ a ∈ S, ∑ b ∈ L, F v a b*F w a b) = ∑ a ∈ S, ∑ b ∈ L, ∑ w ∈ T, F v a b*F w a b := by
      rw [sum_comm];apply sum_congr rfl;intro a _;rw [sum_comm]
    rw [sum_congr rfl (fun v _ => e1 v),sum_comm];apply sum_congr rfl;intro a _;rw [sum_comm]
  rw [y];exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sectionCap (g : Good x) (S : Finset J) (T : Finset I) (sz : S.card=3)
    (par : ∀ v ∈ T, ∀ w ∈ T, sectionDot x S v w=3 ∨ sectionDot x S v w= -1) :
    (∑ a, vec x T a^2)+(∑ a ∈ S, vec x T a^2) + 2*(T.card:ℤ)^2 ≤ 96*T.card := by
  have cell (v : I) (hv : v ∈ T) (w : I) (hw : w ∈ T) :
      dot x v w + sectionDot x S v w + 2 + sectionDot x S v w*sectionDot x Sᶜ v w ≤
      if v=w then 96 else 0 := by
    have e : sectionDot x S v w+sectionDot x Sᶜ v w=dot x v w := sum_add_sum_compl _ _
    split
    · subst w
      have q : sectionDot x S v v=3 := by
        unfold sectionDot;simp only [← sq,Xsq,sum_const,sz];decide
      rw [dot_dist,Dself,q] at e ⊢;omega
    rename_i n;have h := dotMax g n;rcases par v hv w hw with u|u <;> rw [u] at e ⊢ <;> omega
  have t := sum_le_sum (s:=T) fun v hv => sum_le_sum (s:=T) fun w hw => cell v hv w hw
  have p (v : I) (hv : v ∈ T) : (∑ w ∈ T, if v=w then (96:ℤ) else 0)=96 := by simp [hv]
  rw [sum_congr rfl p] at t
  simp only [sum_add_distrib,sectionMass,sum_const,nsmul_eq_mul,← crossVec,← sq] at t
  nlinarith only [t,sectionMix x S Sᶜ T]

end A25.EvenCase