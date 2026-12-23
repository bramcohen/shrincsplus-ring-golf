import Uniform2754LightScreenRenew

/-! UNTESTED. A decoder that does not read the key is stable under the refresh.

In the files of `assess` (`LocalAvg`, `Draws`) the decoder is a function `BitVec 256 -> Option Answer` of the answer alone: `ST dec` and `SF dec` take it as a plain argument, and
`decodeLaw dec = dec <$> $ᵗ (BitVec 256)`. The key-indexed decoder `Snapshot D -> BitVec 256 -> Option Answer` of the `Replay` files (`posterior`, `stakes`, `sideDraw`) is a free parameter that no
public file instantiates with a strong or wide decoder, so no proof about failure profile or key data exists. For the constant decoder `fun _ => dec0` the stability premise `hdec` holds for
every refresh by `rfl` (`const_stable`), and `actual_le_refreshed_stake_const` is `actual_le_refreshed_stake` at that decoder with `hdec` discharged. A decoder that does read the key still
needs its own stability proof; none is given here. -/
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
variable (a : Player) (Q : Nat) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)

/-- UNTESTED. A decoder that ignores the key is stable under the refresh. -/
theorem const_stable (dec0 : BitVec 256 → Option Answer) (ok : Salted.Contains D) :
    ∀ (x : Snapshot D) (r : Starts),
      (fun _ : Snapshot D => dec0) (Salted.refreshed ok x r) = (fun _ : Snapshot D => dec0) x :=
  fun _ _ => rfl

include pos in
/-- UNTESTED. The aggregate bound at the refreshed key for a key-independent decoder, with the stability premise discharged. -/
theorem actual_le_refreshed_stake_const (dec0 : BitVec 256 → Option Answer) (ok : Salted.Contains D)
    (complete : Extends D) :
    let p := search (factory sites roots cb)
    expectedValue (extended sites roots cb (sideDraw (fun _ : Snapshot D => dec0) a))
        (Experiment.actual seed p.plan (remaining (machinePrograms candidate) a Q D p.order loss)) ≤
      expectedValue (poolKeys sites roots cb) (fun x =>
        expectedValue (sideDraw (fun _ : Snapshot D => dec0) a x) (fun s =>
          expectedValue (startTable Message)
            (fun r => stake sites roots cb (fun _ : Snapshot D => dec0) a Q loss (Salted.refreshed ok x r,s)))) :=
  actual_le_refreshed_stake sites roots cb (fun _ => dec0) a Q loss pos ok complete (const_stable dec0 ok)

#print axioms const_stable
#print axioms actual_le_refreshed_stake_const
end
end Alias29.Shortage.Replay
