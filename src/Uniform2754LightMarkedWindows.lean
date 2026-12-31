import Uniform2754ChainRadiusProofJointShiftLightTotal
import Uniform2754LightWalkFees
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
/-- UNTESTED.  The start window determines the marked state: `Paired.Duty.start` is injective. -/
theorem start_injective : Function.Injective Paired.Duty.start := by
  intro s t h
  rcases s with ⟨⟨k,x,y,z⟩,a,b,c⟩
  rcases t with ⟨⟨k',x',y',z'⟩,a',b',c'⟩
  have h' : (⟨k,x,y,z,a,b,c⟩ : Window) = ⟨k',x',y',z',a',b',c'⟩ := h
  simp only [Window.mk.injEq] at h'
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h'
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

/-- UNTESTED.  The start windows of the marked states of `allMarked q` are exactly the windows that fit,
carry tags at most one, and have a zero tag when the age count is zero. -/
theorem mem_image_start (q : ℕ) (w : Window) :
    w ∈ (allMarked q).image Paired.Duty.start ↔
      valid w q ∧ w.tx ≤ 1 ∧ w.ty ≤ 1 ∧ w.tz ≤ 1 ∧ (w.x = 0 → w.tx = 0) ∧ (w.y = 0 → w.ty = 0) ∧
        (w.z = 0 → w.tz = 0) := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    have hs := (memUniverse s q).mp hs
    rcases s with ⟨⟨k,x,y,z⟩,a,b,c⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hs
    simp only [Counts.size] at h1
    show valid ⟨k,x,y,z,a,b,c⟩ q ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ (x = 0 → a = 0) ∧ (y = 0 → b = 0) ∧
      (z = 0 → c = 0)
    simp only [valid]
    have g1 : k + x + y + z ≤ q := h1
    have g2 : a ≤ x := h2
    have g3 : b ≤ y := h3
    have g4 : c ≤ z := h4
    refine ⟨g1, h5, h6, h7, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · intro h
    obtain ⟨hv, h1, h2, h3, h4, h5, h6⟩ := h
    rcases w with ⟨k,x,y,z,a,b,c⟩
    simp only [valid] at hv h1 h2 h3 h4 h5 h6
    refine mem_image.mpr ⟨⟨⟨k,x,y,z⟩,a,b,c⟩, (memUniverse _ q).mpr ?_, rfl⟩
    simp only [Sound, Counts.size]
    refine ⟨by omega, by omega, by omega, by omega, h1, h2, h3⟩

/-- UNTESTED.  A sum over the marked states of `allMarked q` is the same sum over their start windows
(each window occurs once). -/
theorem sum_allMarked_windows (q : ℕ) (f : Window → ℕ) :
    ∑ s ∈ allMarked q, f (Paired.Duty.start s) = ∑ w ∈ (allMarked q).image Paired.Duty.start, f w :=
  (sum_image fun a _ b _ h => start_injective h).symm

/-- UNTESTED.  The start windows of `allMarked q` are canonical windows. -/
theorem canon_start_marked (q : ℕ) (s : Marked) (hs : s ∈ allMarked q) :
    canon (Paired.Duty.start s) q := by
  have h := (mem_image_start q _).mp (mem_image_of_mem _ hs)
  obtain ⟨hv, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hv, by omega, by omega, by omega, h4, h5, h6⟩

#print axioms start_injective
#print axioms mem_image_start
#print axioms sum_allMarked_windows
#print axioms canon_start_marked
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
