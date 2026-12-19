import LeapsInBounds.Proofs.A25.OpenBills4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

/-- V is the deficit outside the two endpoints; R counts degree-four rows. -/
def gate (K B V R Y d l : ℤ) : Prop :=
    5 ≤ K ∧ K ≤ 15 ∧ K%2=1 ∧ 0 ≤ B ∧ 0 ≤ R ∧ R ≤ V ∧
    4*(Y-R) ≤ K*(V-R) ∧ (9 ≤ K → 5*(Y-R) ≤ K*(V-R)) ∧
    (V-R≤3 → Y-R≤V-R) ∧ (V-R≤4 → 4*(Y-R)≤7*(V-R)) ∧
    (B+R<30 → B+2*(2+V)<36 → K ≤ Y+min 1 d*l) ∧
    (B+R<20 → 2*K ≤ Y+min 2 d*l) ∧ (B+R<10 → 4*K ≤ Y+min 4 d*l)

theorem openGate (g : Good x) (e : 20 ≤ D x i j) :
    gate (parityCount x) (N x 14) (260-N x 18+deg x 18 i+deg x 18 j) (∑ v, residualD x v)
      (∑ v ∈ ({i,j} : Finset I)ᶜ, blindMass x v) (blockPair x i j) (25-D x i j) := by
  have ne : i≠j := by rintro rfl;rw [Dself] at e;omega
  have a := activeRange g
  obtain ⟨w,t⟩ := pairResidual g e
  have h := blindStore g ({i,j} : Finset I)ᶜ
  dsimp only at h
  rw [w,pairDef g ne] at h;rw [pairDef g ne] at t
  refine ⟨a.1,a.2.1,a.2.2,sum_nonneg (fun v _ => deg_nn _ _ _),sum_nonneg (fun v _ => residualNN _ _),
    by omega,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_,?_,?_⟩
  · intro b c;simpa only [one_mul] using openCharge g e (r:=1) (.inl ⟨rfl,b,by omega⟩)
  · intro b;exact openCharge g e (r:=2) (.inr (.inl ⟨rfl,b⟩))
  intro b;exact openCharge g e (r:=4) (.inr (.inr ⟨rfl,b⟩))

lemma gateShort (K B V R Y d D q : ℤ) (h : gate K B V R Y d 5) (n : 10 ≤ q) (u : q%2=0)
    (b : 2*(3*q+B-16)+(K-11)^2 ≤ 64) (v : V=q-10+D) (lo : 0 ≤ D) (hi : D ≤ 5)
    (p : d=if D=0 then 2 else if D≤3 then 1 else 0) : False := by
  unfold gate at h
  obtain ⟨h1,h2,h3,_,_,_,_,_,_,_,_,_,_⟩ := h
  rcases (show K=5 ∨ K=7 ∨ K=9 ∨ K=11 ∨ K=13 ∨ K=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num at * <;> split_ifs at p <;> subst d <;> norm_num at * <;> omega

lemma gateLong (K B V R Y q : ℤ) (h : gate K B V R Y 2 3) (n : 12 ≤ q) (u : q%2=0)
    (b : 2*(3*q+B-30)+(K-11)^2 ≤ 64) (v : V=q-10) : False := by
  unfold gate at h
  obtain ⟨h1,h2,h3,_,_,_,_,_,_,_,_,_,_⟩ := h
  rcases (show K=5 ∨ K=7 ∨ K=9 ∨ K=11 ∨ K=13 ∨ K=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num at * <;> omega

end A25.EvenCase
