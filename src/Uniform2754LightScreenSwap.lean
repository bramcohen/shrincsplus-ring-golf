import Uniform2754LightScreenRefresh
import Uniform2754LightScreenCoinAvg

/-! UNTESTED. Commuting the new starts past the side draw.

If the decoder is stable under the refresh, `dec (refreshed ok x r) = dec x`, then the side draw is the same law for the refreshed key as for the key: `sideDraw dec a x` reads the decoder, and the
secret key `x.1.1`, which `refreshed` keeps. Then the average over the starts and the side draw commute (`expectedValue_swap`), keeping the stake, or any `F`, evaluated on the refreshed key
(`extended_swap`). `renewed` and `liveHash` are not assumed unchanged: they stay inside `F` on `refreshed ok x r`. -/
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
variable (dec : Snapshot D → BitVec 256 → Option Answer) (a : Player)

/-- UNTESTED. With a stable decoder the side draw of the refreshed key is the side draw of the key. -/
theorem sideDraw_refreshed (ok : Salted.Contains D) (x : Snapshot D) (r : Starts)
    (hdec : dec (Salted.refreshed ok x r) = dec x) :
    sideDraw dec a (Salted.refreshed ok x r) = sideDraw dec a x := by
  unfold sideDraw
  rw [hdec]
  rfl

/-- UNTESTED. The starts commute past the side draw; `F` stays evaluated on the refreshed key. -/
theorem extended_swap (ok : Salted.Contains D)
    (hdec : ∀ x r, dec (Salted.refreshed ok x r) = dec x) (F : Snapshot D × Side → ℝ≥0∞) :
    expectedValue (extended sites roots cb (sideDraw dec a)) F =
      expectedValue (poolKeys sites roots cb) (fun x =>
        expectedValue (sideDraw dec a x) (fun s =>
          expectedValue (startTable Message) (fun r => F (Salted.refreshed ok x r,s)))) := by
  rw [extended_refresh sites roots cb (sideDraw dec a) ok F]
  apply congrArg (expectedValue _)
  funext x
  simp only [sideDraw_refreshed dec a ok x _ (hdec x _)]
  exact Short2755.Primary.RootGame.Alias29.External.Projection.expectedValue_swap _ _ _

#print axioms sideDraw_refreshed
#print axioms extended_swap
end
end Alias29.Shortage.Replay
