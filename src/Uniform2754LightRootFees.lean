import Uniform2754LightWalkFees
import Uniform2754ChainRadiusProofJointShiftLightTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later
/-- UNTESTED.  The start window of `origin l` is canonical when `l ≤ q`. -/
theorem canon_origin (l q : ℕ) (h : l ≤ q) : canon (Paired.Duty.start (origin l)) q := by
  show canon ⟨l,0,0,0,0,0,0⟩ q
  dsimp only [canon, valid]
  exact ⟨by omega, by decide, by decide, by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- UNTESTED.  The start window of a young marking of `allMarked q` is canonical (tags at most one and below
their counts, `Sound`). -/
theorem canon_start_young (q : ℕ) (y : Marked) (hy : y ∈ (allMarked q).image young) :
    canon (Paired.Duty.start y) q := by
  have hs := ((markedYoung q y).mp hy).1
  rcases y with ⟨⟨k,x,y',z⟩,a,b,c⟩
  show canon ⟨k,x,y',z,a,b,c⟩ q
  dsimp only [canon, valid, Sound, Counts.size] at hs ⊢
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hs
  exact ⟨by omega, by omega, by omega, by omega, fun hx => by omega, fun hx => by omega,
    fun hx => by omega⟩

/-- UNTESTED.  The root of a load is bounded by one step on the sixth stage ceiling (`walk_seven_le`). -/
theorem finalRoot_le_of_fees (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ)
    (Φ : ℕ → Paired.Duty.Numeric.Kernel)
    (h0 : ∀ a x, canon x q → (fun h _ w => fast 5 R i q d h false w) a true x ≤ Φ 0 a true x)
    (hs : ∀ m, m < 7 → ∀ j w, canon w q →
      ∑ n ∈ range (q+1), vectorCost 5 (Event.width i) (7-(m+1)) q w j true
        (incomingWord (Event.width i) (7-(m+1)) q w) (Φ m) n ≤ Φ (m+1) j true w)
    (hl : l ≤ q) (B : ℕ)
    (hroot : ∑ n ∈ range (q+1), vectorCost 5 (Event.width i) 0 q (Paired.Duty.start (origin l)) false false
      (incomingWord (Event.width i) 0 q (Paired.Duty.start (origin l))) (Φ 6) n ≤ B) :
    finalRoot R i q d l ≤ B :=
  walk_seven_le 5 (Event.width i) q (fun h _ w => fast 5 R i q d h false w) Φ h0 hs false false _
    (canon_origin l q hl) B hroot

/-- UNTESTED.  The choose-weighted root sum of the terminal ticket is below the same sum of root bounds. -/
theorem rootSum_le (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (B : ℕ → ℕ)
    (hB : ∀ l, finalRoot R i q d l ≤ B l) :
    ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * finalRoot R i q d l) ≤
      ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * B l) :=
  sum_le_sum fun l _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hB l))

/-- UNTESTED.  The stage `b` of the terminal ticket (`p = 7 - b`, `p = 1 .. 6`) is below `T` as soon as the
same sum computed with the stage ceiling `Φ (7-(b+1))` in place of the walk is. -/
theorem finalStage_le_of_fees (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ)
    (Φ : ℕ → Paired.Duty.Numeric.Kernel)
    (h0 : ∀ a x, canon x q → (fun h _ w => fast 5 R i q d h false w) a true x ≤ Φ 0 a true x)
    (hs : ∀ m, m < 7 → ∀ j w, canon w q →
      ∑ n ∈ range (q+1), vectorCost 5 (Event.width i) (7-(m+1)) q w j true
        (incomingWord (Event.width i) (7-(m+1)) q w) (Φ m) n ≤ Φ (m+1) j true w)
    (T : ℕ)
    (hstage : ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
      vectorCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
        (incoming q (Event.width i) b.val 14 y (V y)) (Φ (7-(b.val+1))) n ≤ T) :
    finalStage R i q d b V ≤ T := by
  have hG := walk_le_of_fees 5 (Event.width i) q (fun h _ w => fast 5 R i q d h false w) Φ h0
    (fun m hm i' w hw => hs m hm i' w hw) (7-(b.val+1)) (by omega)
  unfold finalStage
  dsimp only
  exact (sum_le_sum fun y hy => sum_le_sum fun n _ =>
    nextLe 5 (Event.width i) b.val q _ (canon_start_young q y hy) false false _ _ _ n hG).trans hstage

#print axioms canon_origin
#print axioms canon_start_young
#print axioms finalRoot_le_of_fees
#print axioms rootSum_le
#print axioms finalStage_le_of_fees
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
