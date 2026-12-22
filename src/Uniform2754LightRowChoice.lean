import Uniform2754LightMarkedPrefix
import Uniform2754LightMarkedRoot

/-! UNTESTED. Small prefixes can use their single comparison even when a large neighbor needs separate tile bounds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def PrefixChoice (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (T W : Arrivals) (b : ℕ) (i : Fin 3) (a : ℕ) : Prop :=
  F.markedRowCheck t hits T W b i a = true ∨
    ∃ v : ℕ → ℕ → ℕ, (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      markedPrefixTile t F.cuts F.first b i (T i b) (W i b) k x ≤ v k x) ∧
      markedPrefixTotal t b i v a = true

theorem markedRows_of_choices (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (T W : Arrivals) (a : ℕ → Fin 3 → ℕ)
    (roots : ∀ i, F.markedRootCheck t hits i (a 0 i) = true)
    (prefixes : ∀ b, 1 ≤ b → b ≤ 7 → ∀ i, F.PrefixChoice t hits T W b i (a b i)) :
    ∀ b < 8, ∀ i, F.markedRowCheck t hits T W b i (a b i) = true := by
  intro b hb i
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · exact F.markedRowCheck_zero t hits T W i _ (roots i)
  rcases prefixes b pos (by omega) i with direct | ⟨v, bounds, paid⟩
  · exact direct
  · exact F.markedRowCheck_of_tiles t hits T W b pos i v _ bounds paid

#print axioms markedRows_of_choices
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
