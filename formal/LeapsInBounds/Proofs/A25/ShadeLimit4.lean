import LeapsInBounds.Proofs.A25.LongPick4
namespace A25.EvenCase
open Finset
set_option maxHeartbeats 5000000
variable {x : Code 54} {i j k : I}

lemma smallCrowns (g : Good x) (p : N x 14+parityCount x<39) : circ x≤4 := by
  have := circEven g;have := circCap g;have y := circPrice g
  by_contra! h;have e : circ x=6 := by omega
  rw [e] at y;norm_num at y;omega
lemma shade250 (g : Good x) (n : N x 18=250) :
    N x 14+parityCount x<35 ∧ (parityCount x≤9 → N x 14 ≤ 18) ∧
    (N x 22=2 → 9 ≤ parityCount x) ∧
    2*parityCount x ≤ 2*(Lit x+5*(∑ v, zen x v))+3*N x 22 := by
  obtain ⟨s,t⟩ := shape250 g n;have b := budget32 g;have c := slackCap g
  have f : N x 14+parityCount x<35 ∧ (parityCount x≤9 → N x 14 ≤ 18) ∧ (N x 22=2 → 9 ≤ parityCount x) := by
    have h := sevenFee g
    rcases active713 g with k|k|k|k <;> rw [k] at b <;> norm_num at b <;> omega
  refine ⟨f.1,f.2.1,f.2.2,?_⟩
  have := active713 g;have := (scoreFloor g).1;have := smallCrowns g (by omega)
  rcases t with y|y
  · apply litSingle g;intro a u hu m l;have := cornerLight g hu m l;omega
  exact crownShadow g f.1 (by omega) (by omega) (by omega) (by omega)
lemma shadeArith (K A B R U Y Z : ℤ) (ko : K=7 ∨ K=9 ∨ K=11 ∨ K=13)
    (pairs : (A=0 ∧ U≤4) ∨ (A=2 ∧ 9≤K ∧ B≤18))
    (bk : K≤9 → B≤18) (pos : 0≤R ∧ 0≤U ∧ 0≤Z) (fee : U+R+2*Z ≤ 5)
    (h : 4*Y ≤ K*U ∧ (9 ≤ K → 5*Y ≤ K*U) ∧ (U≤3 → 2*Y≤U) ∧ (U≤4 → 4*Y≤7*U))
    (d : 2*K ≤ 2*(Y+5*Z)+3*A) (e : B+R<20 → 4*K ≤ 2*(Y+5*Z)+6*A) : False := by
  rcases ko with rfl|rfl|rfl|rfl <;> norm_num at h <;> omega

theorem no250 (g : Good x) (n : N x 18=250) : False := by
  obtain ⟨p,q,k,d⟩ := shade250 g n
  have y := looseSum g;have := shape250 g n;have := smallCrowns g (by omega);have := (scoreFloor g).1
  have r := sum_nonneg (s:=univ) fun i _ => residualNN x i
  have z := sum_nonneg (s:=univ) fun i _ => zenNN x i
  apply shadeArith (parityCount x) (N x 22) (N x 14) (∑ v, residualD x v) (Loose x) (Lit x) (∑ v, zen x v)
    (active713 g) (by omega) q ⟨r,y.1,z⟩ (by omega) (looseBounds g p) d
  intro h;have := litMulti g (.inr (.inl ⟨rfl,h⟩) : darkNeed x 2);omega

theorem cap248 (g : Good x) : N x 18 ≤ 248 := by
  have := cap250 g;have := countEven x 18 (by decide);have : N x 18≠250 := no250 g;omega

end A25.EvenCase
