import LeapsInBounds.Proofs.A25.DuoResult4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

variable {a b : J} {u : ℤ} {C F : Finset I} {w : I → ℤ} {l : I}

lemma insideHard (g : Good x) (hu : u=1 ∨ u= -1) (l : lightBank x a u) (m : (bank x a u).card=28) :
    30 ≤ N x 14+(∑ v, residualD x v) ∨ 36 ≤ N x 14+2*(∑ v ∈ bank x a u, tired x v) := by
  have h := midPack g hu l m (sixPay x a u) (midPay x a u) (sixNN x a u) (midNN x a u) (by
    rintro C ⟨c,w,p⟩;exact (midSix g hu p l c m).1) (fun _ _ => hardNormal g hu l m)
  have y := sum_le_sum_of_subset_of_nonneg (f:=residualD x) (subset_univ (bank x a u)) (fun z _ _ => residualNN x z)
  have := offBound x a u
  unfold midPay sixPay at h;simp only [sum_add_distrib,← mul_sum] at h;omega

lemma duoTight (g : Good x) (h : Duo x i j k l)
    (d : N x 14+(∑ v, residualD x v)<30) (t : N x 14+2*(∑ v, tired x v)<38) :
    parityCount x ≤ spare x i j k l+5*blockPair x i j+5*blockPair x k l+3 := by
  let L := same x i j ∩ same x i k
  have w : needsBank x 1 L := by
    intro a u _ hu m
    by_cases c : a ∈ L
    · rw [ite_eq_left c];have := sum_nonneg (s:=bank x a u) fun v _ => shutNN x a u v;omega
    rw [ite_eq_right c,add_zero];apply darkOne;intro b
    have z := (insideHard g hu b m).resolve_left (by omega)
    have allIn (v w : I) (e : D x v w=20) : v ∈ bank x a u := by
      by_contra y;have := tiredOut g e.ge y;omega
    have i0 := allIn i j h.e;have j0 := allIn j i (by rw [Dsymm,h.e]);have k0 := allIn k l h.f
    exact c (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sameSide i0 j0⟩,mem_filter.mpr ⟨mem_univ _,sameSide i0 k0⟩⟩)
  have r := duoBudget g h w;unfold L at r
  have := same_meet x i j k;have := g i k h.ki.symm;have := g j k h.kj.symm;have := h.e;omega

lemma duoHard (g : Good x) (h : Duo x i j k l) :
    let B := N x 14
    let R := ∑ v, residualD x v
    let T := ∑ v, tired x v
    let Y := spare x i j k l+5*blockPair x i j+5*blockPair x k l
    let K := parityCount x
    (B+R<10 → 4*K ≤ Y) ∧ (B+R<20 → 2*K ≤ Y) ∧
    (B+R<30 → B+2*T<36 → K ≤ Y) := by
  have f {r : ℤ} (t : darkNeed x r) : r*parityCount x ≤ spare x i j k l+5*blockPair x i j+5*blockPair x k l := by
    have y : needsBank x r ∅ := by
      intro a u _ hu m;simpa using darkLower g hu m t
    simpa using duoBudget g h y
  dsimp only;refine ⟨fun b => f (.inr (.inr ⟨rfl,b⟩)),fun b => f (.inr (.inl ⟨rfl,b⟩)),?_⟩
  intro b t
  have y : needsBank x 1 ∅ := by
    intro a u _ hu m;simp only [notMem_empty,ite_false,add_zero]
    apply darkOne;intro w;have := insideHard g hu w m;have := tiredOrder x (bank x a u);omega
  simpa using duoBudget g h y

lemma duoTall (g : Good x) (h : Duo x i j k l) :
    let V := 250-N x 18+deg x 18 i+deg x 18 j+(deg x 18 k+deg x 18 l)
    let R := ∑ v, residualD x v
    let Y := spare x i j k l
    0 ≤ R ∧ R ≤ V ∧ 2*(∑ v, tired x v) ≤ 8+V+R ∧
      (V-R≤3 → Y≤V) ∧ (V-R≤4 → 4*(Y-R)≤7*(V-R)) ∧
      4*(Y-R)≤parityCount x*(V-R) ∧ (9≤parityCount x → 5*(Y-R)≤parityCount x*(V-R)) := by
  have a := farTired g h.e.ge;have b := farTired g (i:=j) (j:=i) (by rw [Dsymm,h.e])
  have c := farTired g h.f.ge;have d := farTired g (i:=l) (j:=k) (by rw [Dsymm,h.f])
  let U := quad i j k l
  have z : (∑ v ∈ Uᶜ, residualD x v)=∑ v, residualD x v := by
    have s := sum_add_sum_compl U (residualD x);rw [h.sum4,a.1,b.1,c.1,d.1] at s;simpa using s
  have v : (∑ v ∈ Uᶜ, deficit x v)=250-N x 18+deg x 18 i+deg x 18 j+(deg x 18 k+deg x 18 l) := by
    have s := sum_add_sum_compl U (deficit x);rw [h.sum4,deficitSum4] at s;unfold deficit at *;omega
  have t := sum_add_sum_compl U (tired x);rw [h.sum4,a.2,b.2,c.2,d.2] at t
  have p := sum_le_sum (s:=Uᶜ) fun v _ => show 2*tired x v ≤ deficit x v+residualD x v by
    have := cap18 g v;unfold tired deficit residualD;split_ifs <;> omega
  rw [← mul_sum,sum_add_distrib,z,v] at p
  have y := blindStore g Uᶜ;dsimp only at y;rw [z,v] at y
  dsimp only;refine ⟨sum_nonneg fun v _ => residualNN x v,by omega,by omega,?_,y.2.2.2.2,y.2.1,y.2.2.1⟩
  intro r;have o := y.2.2.2.1 r;unfold U at o;unfold spare;omega

lemma getTwo (g : Good x) (t : N x 20=4 ∧ N x 22=0) : ∃ i j k l, Duo x i j k l := by
  obtain ⟨i,j,e⟩ := middleEdge g
  have y : D x i j=20 := by
    rcases e with e|e
    · exact e
    have := farCount x i j (by omega);rw [e] at this;omega
  obtain ⟨k,l,p,q,z⟩ := more20 g t.1 y
  refine ⟨i,j,k,l,y,z,p,q,?_,?_⟩
  · rintro rfl
    have m := matchEq g y.ge;have u := matchEq g (i:=l) (j:=k) (by rw [Dsymm,z]);exact q (u.symm.trans m)
  rintro rfl
  have m := matchEq g (i:=l) (j:=i) (by rw [Dsymm,y]);have u := matchEq g (i:=l) (j:=k) (by rw [Dsymm,z]);exact p (u.symm.trans m)

end A25.EvenCase
