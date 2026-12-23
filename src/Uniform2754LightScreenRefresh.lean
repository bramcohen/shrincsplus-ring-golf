import Uniform2754LightScreenStake
import Alias29ColumnSaltPool

/-! UNTESTED. The extended average with the starts resampled, as an exact nested identity.

`extended_EV` writes an average over the extended keys as the average over pool keys of the average over the side draw. `fill_EV` of `SaltPool` applied to the whole inner average (side draw
and stake together, both evaluated on the refreshed key) gives `extended_refresh`: the average over the extended keys of any function `F` is the average over pool keys `x`, over new starts `r`,
of the average over the side draw of the refreshed key `refreshed ok x r` of `F`, with the refreshed key inside every term. No invariance of the decoder, the side draw, `renewed` or `liveHash` is
assumed here. Stability of the decoder is needed only to rewrite `sideDraw dec a (refreshed ok x r)` back to `sideDraw dec a x` (next step). -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 3600
set_option exponentiation.threshold 10000

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable {U : Type} (side : Snapshot D → ProbComp U)

/-- UNTESTED. An average over the extended keys is the average over pool keys of the average over the side draw. -/
theorem extended_EV (F : Snapshot D × U → ℝ≥0∞) :
    expectedValue (extended sites roots cb side) F =
      expectedValue (poolKeys sites roots cb) (fun k => expectedValue (side k) (fun s => F (k,s))) := by
  simp only [extended,expectedValue_bind,expectedValue_pure]

/-- UNTESTED. The exact nested identity: resample the starts and keep the refreshed key inside every term. -/
theorem extended_refresh (ok : Salted.Contains D) (F : Snapshot D × U → ℝ≥0∞) :
    expectedValue (extended sites roots cb side) F =
      expectedValue (poolKeys sites roots cb) (fun x =>
        expectedValue (startTable Message) (fun r =>
          expectedValue (side (Salted.refreshed ok x r)) (fun s => F (Salted.refreshed ok x r,s)))) := by
  rw [extended_EV]
  exact Salted.fill_EV sites roots cb ok (fun k => expectedValue (side k) (fun s => F (k,s)))

#print axioms extended_EV
#print axioms extended_refresh
end
end Alias29.Shortage.Replay
