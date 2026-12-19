import LeapsInBounds.Proofs.A25.Acyclic4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 4000000
variable {α : Type} [Fintype α]

def cyc (F G H : α → α → ℤ) := ∑ i, ∑ j, ∑ k, F i j * G j k * H k i
lemma rotate (F G H : α → α → ℤ) : cyc F G H = cyc G H F := by
  unfold cyc; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_comm]; apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro i _; ring
lemma cycAdd (F G H L : α → α → ℤ) (r : ℤ) :
    cyc (fun i j => F i j+r*G i j) H L = cyc F H L + r*cyc G H L := by
  simp only [cyc,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _; ring
lemma cubeAdd (F G : α → α → ℤ) (r : ℤ) :
    let L := fun i j => F i j+r*G i j
    cyc L L L = cyc F F F+3*r*cyc G F F+3*r^2*cyc G G F+r^3*cyc G G G := by
  let L := fun i j => F i j+r*G i j
  have z (U V : α → α → ℤ) : cyc L U V = cyc F U V + r*cyc G U V := cycAdd F G U V r
  change cyc L L L = _
  rw [z,rotate F L L,rotate G L L,z,z,rotate F L F,rotate F L G,rotate G L F,rotate G L G,z,z,z,z,
      rotate F F G,rotate F G F,rotate G F G,rotate F G G]; ring

def diagU [DecidableEq α] (i j : α) : ℤ := if i=j then 1 else 0
lemma traceDiag [DecidableEq α] (F : α → α → ℤ) (sy : ∀ i j, F i j = F j i) :
    cyc diagU F F = ∑ i, ∑ k, F i k ^ 2 := by
  simp only [cyc,diagU,ite_mul,zero_mul,one_mul,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro k _; rw [sy k i,sq]
lemma diagTwice [DecidableEq α] (F : α → α → ℤ) : cyc diagU diagU F = ∑ i, F i i := by
  simp [cyc,diagU,ite_mul]
lemma cubeShift [DecidableEq α] (F : α → α → ℤ) (sy : ∀ i j, F i j = F j i) (r : ℤ) :
    let L := fun i j => F i j+r*diagU i j
    cyc L L L = cyc F F F+3*r*(∑ i, ∑ j, F i j^2)+3*r^2*(∑ i, F i i)+r^3*Fintype.card α := by
  have h := cubeAdd F diagU r
  simpa only [traceDiag F sy,diagTwice,diagU,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one] using h

end A25.EvenCase