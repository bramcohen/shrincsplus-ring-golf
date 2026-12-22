import Alias29ColumnStakes

/-! UNTESTED. The aggregate step: the average actual payoff is at most the average stake.

`extBalance` turns the average over the extended keys (pool key plus side draw) of the actual experiment with reward `r` into the average over the pool keys of `due r`; `stakes` bounds the latter
for `r = remaining (machinePrograms candidate) a Q D p.order loss` by the average over the same extended keys of `stake`. Composed (`actual_le_stake`), with the same side draw `sideDraw dec a`,
the same `Q`, `a`, `loss` and the plan of the same search `p`. The reward is nonnegative because `remaining` is a maximum with zero (`remaining_nonneg`).
This is an inequality of averages over the extended keys only. It does not give the pointwise bound of any one key, fibre table or coin tape, and nothing here says it is the `Screen.traces`
premise. -/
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
variable (a : Player) (Q : Nat) (loss : Pay D)

/-- UNTESTED. The reward of the aggregate step is nonnegative. -/
theorem remaining_nonneg (order : Order D) :
    ∀ i z v, 0 ≤ remaining (machinePrograms candidate) a Q D order loss i z v :=
  fun _ _ _ => le_max_left _ _

/-- UNTESTED. Average actual payoff of the experiment is at most the average stake, over the extended keys. -/
theorem actual_le_stake (pos : ∀ z v y, 0 ≤ loss z v y) (complete : Extends D) :
    let p := search (factory sites roots cb)
    expectedValue (extended sites roots cb (sideDraw dec a))
        (Experiment.actual seed p.plan (remaining (machinePrograms candidate) a Q D p.order loss)) ≤
      expectedValue (extended sites roots cb (sideDraw dec a)) (stake sites roots cb dec a Q loss) := by
  intro p
  rw [extBalance sites roots cb (sideDraw dec a) _ (remaining_nonneg a Q loss p.order)]
  exact stakes sites roots cb dec a Q loss pos complete

#print axioms remaining_nonneg
#print axioms actual_le_stake
end
end Alias29.Shortage.Replay
