import Uniform2754LightJoinedSplit
import Alias29Pooled

/-! UNTESTED. Reconstruct the two integer ceilings from the public setup in
generators/Uniform2754WarmStreams.py at d2421a01. The three units are row 8
of data/Uniform2754WarmWidths.csv at the same revision. -/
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


open Bands.Cohorts.ChainRim.Adjusted.Tight

def warmUnit (i : Fin 3) : ℕ :=
  ![1451620027935089449903377373157061747485,
    445336770853028470707444345112979253508,
    13180874675304041315979012426380311070] i

def warmDivisor (i : Fin 3) (q : ℕ) :=
  596693009720110395494717960980047118663787841796875 * warmUnit i *
    _root_.Short2755.Primary.RootGame.Alias29.Load.pooled i.val q

def warmFactor (i : Fin 3) :=
  10000 * 6839696266108129913239373362133774791326042429587456 *
    _root_.Short2755.Primary.RootGame.Alias29.Load.pooled i.val 8

def warmPair (i : Fin 3) (q : ℕ) : ℕ × ℕ :=
  let d := warmDivisor i q
  let f := warmFactor i
  ((f * Event.width i ^ q + d - 1) / d, (f * 2^192 + d - 1) / d)

def warmCuts (t : Fin 28) : Thresholds :=
  if t.val ≤ 18 then settingsAt t else fun i r => warmPair i (r.val+1)

theorem warmCuts_late (t : Fin 28) (h : 19 ≤ t.val) (i : Fin 3) :
    warmCuts t i t = warmPair i (t.val+1) := by
  rw [warmCuts, if_neg (by omega)]

theorem warmPair_eight (i : Fin 3) : warmPair i 8 = settings8 i 7 := by
  fin_cases i <;> decide +kernel

#print axioms warmPair_eight
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
