import LeapsInBounds.Proofs.A25.ColumnKernel4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

/-- The side where the deleted sign equals u. -/
def bank (x : Code 54) (a : J) (u : ℤ) : Finset I := univ.filter fun i => X x i a=u

def vanishes (x : Code 54) (a : J) (w : I → ℤ) : Prop := ∀ b, b≠a → linX x w b=0

def carrier (w : I → ℤ) : Finset I := univ.filter fun i => w i≠0
lemma onCarrier : i ∈ carrier w ↔ w i ≠ 0 := by simp [carrier]
lemma onBank : i ∈ bank x a u ↔ X x i a=u := by simp [bank]

def circuit (x : Code 54) (a : J) (C : Finset I) : Prop := C.Nonempty ∧ ∃ w, carrier w=C ∧ vanishes x a w

lemma circuitLarge (x : Code 54) (a : J) (m : 24<T.card) : ∃ C ⊆ T, circuit x a C := by
  obtain ⟨w,r,⟨i,h⟩,t⟩ := columnKernel (univ.erase a) (X x) T (by simpa using m)
  refine ⟨carrier w,?_,⟨i,onCarrier.mpr h⟩,w,rfl,fun b hb => t b (by simp [hb])⟩
  intro j hj;by_contra p;exact onCarrier.mp hj (r j p)

lemma atBank (sub : carrier w ⊆ bank x a u) : linX x w a=(∑ i, w i)*u := by
  unfold linX;rw [sum_mul];apply sum_congr rfl;intro i _
  by_cases h : w i=0
  · simp [h]
  rw [onBank.mp (sub (onCarrier.mpr h))]

lemma shortenedNorm (g : Good x) (hu : u=1 ∨ u= -1) (sub : carrier w ⊆ bank x a u) :
    (∑ b ∈ univ.erase a, linX x w b ^2)=24*(∑ i, w i^2)-4*cone x w := by
  have t := linNorm g w
  rw [← add_sum_erase _ _ (mem_univ a),atBank sub,mul_pow,show u^2=1 by rcases hu with rfl|rfl <;> decide,mul_one] at t
  omega

lemma bankAbsolute (g : Good x) (hu : u=1 ∨ u= -1) (sub : carrier w ⊆ bank x a u) (z : vanishes x a w) :
    vanishes x a (fun i => |w i|) := by
  have p : carrier (fun i => |w i|)=carrier w := by ext; simp [onCarrier]
  have n : cone x w ≤ cone x (fun i => |w i|) := by
    apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
    have t := le_abs_self (w i * gap x i j * w j)
    rw [abs_mul,abs_mul,abs_of_nonneg (gapNN g i j)] at t;exact t
  have h := shortenedNorm g hu sub
  rw [sum_eq_zero (fun b hb => by rw [z b (mem_erase.mp hb).1];decide)] at h
  have q := shortenedNorm (w:=fun i => |w i|) g hu (p.symm ▸ sub)
  simp only [sq_abs] at q
  intro b hb
  have l := single_le_sum (f:=fun v => linX x (fun i => |w i|) v ^2) (fun v _ => sq_nonneg _)
    (show b ∈ univ.erase a by simp [hb])
  rw [q] at l
  nlinarith only [n,l,h]

end A25.EvenCase
