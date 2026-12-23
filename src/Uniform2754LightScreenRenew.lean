import Uniform2754LightScreenSwap
import Uniform2754LightScreenFinite

/-! UNTESTED. The refreshed stake, bounded by one, and the aggregate bound in its terms.

For a fixed pool key `x` (fixed secret key and table), fixed side draw `s = (fibre table, coin tape)` and fixed decoder `dec`, the average of `stake` over the new starts at the refreshed key is at most
one (`refreshed_stake_le_one`), from `stake_le_one` at each refreshed key. With stability of the decoder (`hdec`), `extended_swap` turns the aggregate bound `actual_le_stake` into
`actual_le_refreshed_stake`: the average actual payoff over the extended keys is at most the average over pool keys, side draws and new starts of the stake at the refreshed key. -/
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
variable (dec : Snapshot D → BitVec 256 → Option Answer)
variable (a : Player) (Q : Nat) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)

include pos in
/-- UNTESTED. The average over the new starts of the stake at the refreshed key is at most one. -/
theorem refreshed_stake_le_one (ok : Salted.Contains D) (x : Snapshot D) (s : Side) :
    expectedValue (startTable Message)
      (fun r => stake sites roots cb dec a Q loss (Salted.refreshed ok x r,s)) ≤ 1 := by
  calc _ ≤ expectedValue (startTable Message) (fun _ => (1 : ℝ≥0∞)) :=
        expectedValue_mono _ fun r => stake_le_one sites roots cb dec a Q loss pos _
    _ = 1 := expectedValue_const (by simp) _

include pos in
/-- UNTESTED. The aggregate bound with the stake at the refreshed key, under a stable decoder. -/
theorem actual_le_refreshed_stake (ok : Salted.Contains D) (complete : Extends D)
    (hdec : ∀ x r, dec (Salted.refreshed ok x r).1 = dec x.1) :
    let p := search (factory sites roots cb)
    expectedValue (extended sites roots cb (sideDraw dec a))
        (Experiment.actual seed p.plan (remaining (machinePrograms candidate) a Q D p.order loss)) ≤
      expectedValue (poolKeys sites roots cb) (fun x =>
        expectedValue (sideDraw dec a x) (fun s =>
          expectedValue (startTable Message)
            (fun r => stake sites roots cb dec a Q loss (Salted.refreshed ok x r,s)))) := by
  intro p
  rw [← extended_swap sites roots cb dec a ok hdec]
  exact actual_le_stake sites roots cb dec a Q loss pos complete

#print axioms refreshed_stake_le_one
#print axioms actual_le_refreshed_stake
end
end Alias29.Shortage.Replay
