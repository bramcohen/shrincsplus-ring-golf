import Uniform2754LightWarmCuts
import Uniform2754LightCeilIff
import Uniform2754LightPooledPositive

/-! UNTESTED. The cut pairs of WarmCuts without evaluating them: the divisor is positive on 8 <= q <= 28 (pooled_pos) and each cut is below a bound n iff the numerator is at most n times the divisor (ceil_le_iff). No sorry. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

theorem warmUnit_pos (i : Fin 3) : 0 < warmUnit i := by
  fin_cases i <;> decide +kernel

theorem warmDivisor_pos (i : Fin 3) (q : ℕ) (h8 : 8 ≤ q) (h28 : q ≤ 28) : 0 < warmDivisor i q := by
  unfold warmDivisor
  exact Nat.mul_pos (Nat.mul_pos (by decide) (warmUnit_pos i))
    (_root_.Short2755.Primary.RootGame.Alias29.Load.pooled_pos i q h8 h28)

theorem warmPair_fst_le_iff (i : Fin 3) (q : ℕ) (h8 : 8 ≤ q) (h28 : q ≤ 28) (n : ℕ) :
    (warmPair i q).1 ≤ n ↔ warmFactor i * Event.width i ^ q ≤ n * warmDivisor i q := by
  show (warmFactor i * Event.width i ^ q + warmDivisor i q - 1) / warmDivisor i q ≤ n ↔ _
  exact Uniform2754.LightCeil.ceil_le_iff _ _ _ (warmDivisor_pos i q h8 h28)

theorem warmPair_snd_le_iff (i : Fin 3) (q : ℕ) (h8 : 8 ≤ q) (h28 : q ≤ 28) (n : ℕ) :
    (warmPair i q).2 ≤ n ↔ warmFactor i * 2^192 ≤ n * warmDivisor i q := by
  show (warmFactor i * 2^192 + warmDivisor i q - 1) / warmDivisor i q ≤ n ↔ _
  exact Uniform2754.LightCeil.ceil_le_iff _ _ _ (warmDivisor_pos i q h8 h28)

#print axioms warmDivisor_pos
#print axioms warmPair_fst_le_iff
#print axioms warmPair_snd_le_iff
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
