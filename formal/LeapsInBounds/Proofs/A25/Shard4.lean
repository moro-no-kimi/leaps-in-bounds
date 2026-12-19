import LeapsInBounds.Proofs.A25.Bank4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}


variable {a : J} {u : ℤ} {C T : Finset I} {w : I → ℤ}

/-- Positive integral dependence of the punctured sign rows. -/
structure shard (x : Code 54) (a : J) (u : ℤ) (C : Finset I) (w : I → ℤ) : Prop where
  sub : C ⊆ bank x a u
  ne : C.Nonempty
  support : carrier w=C
  nn : ∀ i, 0 ≤ w i
  z : vanishes x a w

lemma circuitShard (g : Good x) (hu : u=1 ∨ u= -1) (sub : C ⊆ bank x a u) (c : circuit x a C) :
    ∃ w, shard x a u C w := by
  obtain ⟨n,v,rfl,y⟩ := c
  exact ⟨fun i => |v i|,sub,n,by ext;simp [onCarrier],fun i => abs_nonneg _,bankAbsolute g hu sub y⟩
lemma shard.pos (p : shard x a u C w) (hi : i ∈ C) : 0 < w i := by
  have := p.nn i;rw [← p.support,onCarrier] at hi;omega
lemma shard.off (p : shard x a u C w) (hi : i ∉ C) : w i=0 := by
  rw [← p.support,onCarrier] at hi;exact not_not.mp hi
lemma shard.mass (p : shard x a u C w) : 0 < ∑ i, w i := by
  obtain ⟨i,hi⟩ := p.ne
  exact (p.pos hi).trans_le (single_le_sum (f:=w) (fun j _ => p.nn j) (mem_univ _))

/-- Internal eigenvector and the external incidence equations in one identity. -/
theorem shardLine (g : Good x) (p : shard x a u C w) (i : I) :
    4*(∑ j, w j*gap x i j)=24*w i+(1-X x i a*u)*(∑ j, w j) := by
  have h := linDot x w i
  rw [sum_eq_single a,atBank (w:=w) (a:=a) (u:=u) (p.support.symm ▸ p.sub)] at h
  · have v (j : I) : w j*dot x i j=w j+(if i=j then 24*w j else 0)-4*(w j*gap x i j) := by
      rw [gapLine g];unfold diagU;split <;> ring
    simp only [v,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum] at h
    linarith only [h]
  · intro j _ hj;rw [p.z j hj,mul_zero]
  simp
lemma shardInner (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ bank x a u) :
    ∑ j, w j*gap x i j=6*w i := by
  have h := shardLine g p i;rw [onBank.mp hi] at h;rcases hu with rfl|rfl <;> omega
lemma shardOuter (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∉ bank x a u) :
    2*(∑ j, w j*gap x i j)=∑ j, w j := by
  have r : X x i a= -u := by have := Xpm x i a;rw [onBank] at hi;omega
  have h := shardLine g p i;rw [r,p.off (fun e => hi (p.sub e))] at h;rcases hu with rfl|rfl <;> omega
lemma shardWall (g : Good x) (hu : u=1 ∨ u= -1) (p : shard x a u C w) (hi : i ∈ bank x a u)
    (n : i ∉ C) (hj : j ∈ C) : gap x i j=0 := by
  have h := single_le_sum (f:=fun v => w v*gap x i v) (fun v _ => mul_nonneg (p.nn _) (gapNN g i v)) (mem_univ j)
  rw [shardInner g hu p hi,p.off n] at h
  by_contra q;have r := mul_pos (p.pos hj) (lt_of_le_of_ne (gapNN g i j) (Ne.symm q));omega

end A25.EvenCase
