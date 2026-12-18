import TrioJointPrice
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
abbrev Valid := {g : Gaps // validGap g}
private theorem ordered (a b c d e f : Fin 17) (ab : a<b) (bc : b<c) (de : d<e) (ef : e<f)
    (h : ({a,b,c}:Finset (Fin 17))={d,e,f}) : a=d ∧ b=e ∧ c=f := by
  have eq (x : Fin 17) : (x=a ∨ x=b ∨ x=c) ↔ (x=d ∨ x=e ∨ x=f) := by
    simpa using (show x ∈ ({a,b,c}:Finset (Fin 17)) ↔ x ∈ ({d,e,f}:Finset (Fin 17)) by rw [h])
  have := eq a
  have := eq d
  have := eq b
  have := eq e
  have := eq c
  have := eq f
  grind
def gapA (g : Valid) : Fin 17 := ⟨g.val.1.val,by omega⟩
def gapB (g : Valid) : Fin 17 := ⟨g.val.1.val+g.val.2.1.val+1,by
  have h := g.property
  unfold validGap latePoint midPoint checkpoints at h
  omega⟩
def gapC (g : Valid) : Fin 17 := ⟨g.val.1.val+g.val.2.1.val+g.val.2.2.val+2,by
  have h := g.property
  unfold validGap latePoint midPoint checkpoints at h
  omega⟩
theorem countGaps : Fintype.card Valid ≤ 680 := by
  have ab (g) : gapA g < gapB g := by simp [gapA,gapB,Fin.lt_def]
  have bc (g) : gapB g < gapC g := by simp [gapB,gapC,Fin.lt_def]
  let v (g : Valid) := ({gapA g,gapB g,gapC g}:Finset (Fin 17))
  let T := (univ (α:=Fin 17)).powersetCard 3
  have maps : Set.MapsTo v ↑(univ : Finset Valid) ↑T := by
    intro g _
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [v,(ab g).ne,(bc g).ne,((ab g).trans (bc g)).ne]⟩
  have inj : Set.InjOn v ↑(univ : Finset Valid) := by
    intro g _ k _ he
    obtain ⟨ha,hb,hc⟩ := ordered _ _ _ _ _ _ (ab g) (bc g) (ab k) (bc k) he
    simp only [gapA,gapB,gapC,Fin.mk.injEq] at ha hb hc
    exact Subtype.ext (Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  have h := card_le_card_of_injOn v maps inj
  rw [card_univ] at h
  exact h.trans (by simp [T]; decide)

variable {q : ℕ} (D : Finset (Fin q))
abbrev marked (B : Fin q → Path) :=
    ∃ g : Valid, ∃ j : LongMark 0, D ⊆ Rare.hits (indicatorOf 0 g.val j) 1 B
private theorem eachGap (hD : D.card=4) (g : Valid) (j : LongMark 0) :
    umean (Fin q → Path) (fun B =>
       if D ⊆ Rare.hits (indicatorOf 0 g.val j) 1 B then 1 else 0) ≤ (1/2^33:ℚ)^4 := by
  let f := indicatorOf 0 g.val j
  let p (B : Fin q → Path) := ∏ i, Rare.factor f 1 D i (B i)
  have point (B) : (if D ⊆ Rare.hits f 1 B then (1:ℚ) else 0) ≤ p B := by
    split
    · rename_i h
      exact (show p B=1 by
        apply prod_eq_one
        intro i _
        by_cases hi : i ∈ D
        · simp [Rare.factor,hi,(mem_filter.mp (h hi)).2]
        simp [Rare.factor,hi]).ge
    exact prod_nonneg fun i _ => by unfold Rare.factor; split_ifs <;> norm_num
  apply (umean_mono point).trans
  unfold p
  rw [Rare.independent]
  have eq : (∏ i : Fin q, if i ∈ D then (1/2^33:ℚ) else 1) = (1/2^33:ℚ)^4 := by
    rw [prod_ite]
    simp [hD]
  rw [←eq]
  apply prod_le_prod
  · intro i _
    exact umean_nonneg fun _ => by unfold Rare.factor; split_ifs <;> norm_num
  intro i _
  change umean Path (fun v => Rare.factor f 1 D i v) ≤ _
  by_cases hi : i ∈ D
  · simpa only [Rare.factor,hi,if_true,f,Nat.add_zero] using
      indicatorCap 0 g.val ⟨g.property,Nat.zero_le _⟩ j
  simp [Rare.factor,hi,umean_const]
theorem markRate (hD : D.card=4) :
    umean (Fin q → Path) (fun B => if marked D B then 1 else 0) ≤ 680*2049^3/2048^12 := by
  apply (someEvent (fun g : Valid => fun B : Fin q → Path =>
    ∃ j : LongMark 0, D ⊆ Rare.hits (indicatorOf 0 g.val j) 1 B)
    _ (fun g => someEvent (fun j : LongMark 0 => fun B : Fin q → Path =>
       D ⊆ Rare.hits (indicatorOf 0 g.val j) 1 B) _ (eachGap D hD g))).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr countGaps) (by positivity)).trans
  norm_num [LongMark,Triple,Fintype.card_prod,Fintype.card_fin]
#print axioms markRate
end Window
end
end Short2755.Primary.TrioCross
