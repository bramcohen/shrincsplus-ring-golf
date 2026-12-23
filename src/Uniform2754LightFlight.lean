import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2754ChainWarmProofTraceReady

/-! UNTESTED. Read thresholds from the same stream setup whose six stages
were checked. The generated stream files are needed only at instantiation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bulk.Capped (grid)
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open PhysicalSum.ChainRim.PackedRow
open Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

structure FlightLane (u q : ℕ) where
  early : ℕ
  late : ℕ
  passed : (List.range 6).all (binding grid u q early late).test = true

/-- Apply to e.g. Stream16Q20.s and Stream16Q20.allStages. -/
def FlightLane.ofStream (s : WarmCore.Intake.Light.Setup)
    (passed : (List.range 6).all (binding grid s.u s.q s.early s.late).test = true) :
    FlightLane s.u s.q := ⟨s.early, s.late, passed⟩

structure FlightRow (q : ℕ) where
  a : FlightLane 16 q
  b : FlightLane 32 q
  c : FlightLane 64 q

def FlightRow.pair {q : ℕ} (r : FlightRow q) (i : Fin 3) : ℕ × ℕ :=
  ![(r.a.early, r.a.late), (r.b.early, r.b.late), (r.c.early, r.c.late)] i

theorem FlightRow.checked {q : ℕ} (r : FlightRow q) (i : Fin 3) :
    (List.range 6).all (binding grid (Event.width i) q (r.pair i).1 (r.pair i).2).test = true := by
  fin_cases i
  · exact r.a.passed
  · exact r.b.passed
  · exact r.c.passed

structure LateFlight where
  q20 : FlightRow 20
  q21 : FlightRow 21
  q22 : FlightRow 22
  q23 : FlightRow 23
  q24 : FlightRow 24
  q25 : FlightRow 25
  q26 : FlightRow 26
  q27 : FlightRow 27
  q28 : FlightRow 28

def LateFlight.cuts (f : LateFlight) : Thresholds := fun i t =>
  match t.val with
  | 19 => f.q20.pair i
  | 20 => f.q21.pair i
  | 21 => f.q22.pair i
  | 22 => f.q23.pair i
  | 23 => f.q24.pair i
  | 24 => f.q25.pair i
  | 25 => f.q26.pair i
  | 26 => f.q27.pair i
  | 27 => f.q28.pair i
  | _ => (0, 0)

theorem LateFlight.flight (f : LateFlight) :
    ∀ t : Fin 28, 19 ≤ t.val → Check grid f.cuts t := by
  rintro ⟨n, hn⟩ lo _ i
  change 19 ≤ n at lo
  interval_cases n
  · exact f.q20.checked i
  · exact f.q21.checked i
  · exact f.q22.checked i
  · exact f.q23.checked i
  · exact f.q24.checked i
  · exact f.q25.checked i
  · exact f.q26.checked i
  · exact f.q27.checked i
  · exact f.q28.checked i

#print axioms LateFlight.flight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
