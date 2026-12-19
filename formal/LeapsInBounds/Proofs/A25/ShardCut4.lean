import LeapsInBounds.Proofs.A25.Shard4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

lemma bankZero (g : Good x) (hu : u=1 ∨ u= -1) (sub : carrier w ⊆ bank x a u)
    (eq : ∀ i ∈ carrier w, (∑ j, w j*gap x i j)=6*w i) : vanishes x a w := by
  have l (i : I) : (∑ j, w i*gap x i j*w j)=6*w i^2 := by
    by_cases p : i ∈ carrier w
    · have y := congrArg (fun t => w i*t) (eq i p)
      rw [mul_sum] at y
      simp only [mul_assoc] at y ⊢;simp only [mul_comm (w _) (gap x _ _)] at y;rw [y];ring
    have e : w i=0 := not_not.mp (fun h => p (onCarrier.mpr h));simp [e]
  have h := shortenedNorm g hu sub;unfold cone at h;simp only [l,← mul_sum] at h
  intro b hb
  have t := single_le_sum (f:=fun v => linX x w v ^2) (fun v _ => sq_nonneg _) (show b ∈ univ.erase a by simp [hb])
  nlinarith only [h,t]

/-- On a single side, deleting a whole positive dependence preserves every other
relation after restriction: the wall between the two parts is orthogonal. -/
lemma shardCut (g : Good x) (hu : u=1 ∨ u= -1) {B : Finset I} {v : I → ℤ}
    (p : shard x a u C w) (q : shard x a u B v) (n : (C \ B).Nonempty) : circuit x a (C \ B) := by
  let r (j : I) := if j ∈ B then 0 else w j
  have s : carrier r=C \ B := by
    ext j;rw [onCarrier,mem_sdiff,← p.support,onCarrier];unfold r;split <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true, and_false,and_true]
  refine ⟨n,r,s,bankZero g hu ?_ ?_⟩
  · rw [s];exact fun _ h => p.sub (mem_sdiff.mp h).1
  intro i hi;rw [s,mem_sdiff] at hi
  have u0 := p.sub hi.1
  rw [show r i=w i from ite_eq_right hi.2,← shardInner g hu p u0]
  apply sum_congr rfl;intro j _;unfold r;split
  · rename_i e;rw [shardWall g hu q u0 hi.2 e];ring
  rfl

def atomBank (x : Code 54) (a : J) (C : Finset I) := circuit x a C ∧
  ∀ B ⊆ C, circuit x a B → C ⊆ B

lemma pickAtom (x : Code 54) (a : J) (m : 24<T.card) : ∃ C ⊆ T, atomBank x a C := by
  classical
  obtain ⟨U,r,t⟩ := circuitLarge x a m
  let F := T.powerset.filter (circuit x a)
  have y : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr r,t⟩
  obtain ⟨C,c,z⟩ := exists_min_image F card ⟨_,y⟩
  obtain ⟨h,k⟩ := mem_filter.mp c
  have l := mem_powerset.mp h
  refine ⟨C,l,k,?_⟩;intro B s w
  have e := z B (mem_filter.mpr ⟨mem_powerset.mpr (s.trans l),w⟩)
  exact (eq_of_subset_of_card_le s e).symm.subset

end A25.EvenCase