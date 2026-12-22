import Uniform2754T2Sources
import Uniform2754LightAutoUnits

/-! UNTESTED. One rounded entry per seed suffices. In particular,
zero seeds pay nothing, even when the row unit is very large. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2400000

def firstSeedLimit (q seed : ℕ) :=
  (2^144 * seed + rowUnit gridUnit q - 1) / rowUnit gridUnit q

theorem firstSeedLimit_le (q seed cap : ℕ) :
    firstSeedLimit q seed ≤ cap ↔ 2^144 * seed ≤ cap * rowUnit gridUnit q := by
  have pos : 0 < rowUnit gridUnit q := by unfold rowUnit gridUnit; positivity
  constructor
  · intro h
    exact (_root_.Uniform2754.LightRecordCeiling.ceil_mul_ge (2^144 * seed) _ pos).trans
      (Nat.mul_le_mul_right _ h)
  · intro h
    unfold firstSeedLimit
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega

theorem firstSeedLimit_zero (q : ℕ) : firstSeedLimit q 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [firstSeedLimit_le]
  simp

theorem firstSource_of_seed (q : ℕ) (seed : Window → ℕ)
    (bound : ∀ (i : Fin 3) w, domain q w →
      (∑ d : Fin 4, fast 5 gridUnit i q d false true w) ≤ seed w) :
    FirstSource q (fun w => firstSeedLimit q (seed w)) := by
  intro i w hw
  exact (Nat.mul_le_mul_left (2^144) (bound i w hw)).trans
    ((firstSeedLimit_le q (seed w) _).mp le_rfl)

#print axioms firstSource_of_seed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
