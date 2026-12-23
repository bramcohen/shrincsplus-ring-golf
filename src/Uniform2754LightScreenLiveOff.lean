import Uniform2754LightScreenPickRoot

/-! UNTESTED. `liveHash_off` of `ScreenOutside` without its pick premises.

The left and root pick facts of `ScreenPickLeft` and `ScreenPickRoot` discharge `hpl` and `hpr`, so the live hash of the refreshed key equals that of the key at every unframed query that is no secret
address, for every `r`, `fib`, `T`, `v`, `y` and with no premise (`liveHash_off_actual`); at a query with low bits not two the secret-address premise also goes (`liveHash_off_plain`). -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

variable {D : Finset Query}

/-- UNTESTED. The live hash of the refreshed key equals that of the key at every unframed non-secret query, with no premise. -/
theorem liveHash_off_actual (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (q : Query)
    (hq : ∀ m, q ≠ secretAt x.1.1 m) (hframe : frame q = none) :
    liveHash sites roots cb (Salted.refreshed ok x r) fib T v y q = liveHash sites roots cb x fib T v y q :=
  liveHash_off sites roots cb ok x r fib T v y q hq (left_pick_fill sites roots cb ok x.1.1 x.1.2 r)
    (root_pick_install_fill sites roots cb ok x.1.1 x.1.2 r v) hframe

/-- UNTESTED. At a plain query there is no premise at all. -/
theorem liveHash_off_plain (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (q : Query) (hq : Plain q) :
    liveHash sites roots cb (Salted.refreshed ok x r) fib T v y q = liveHash sites roots cb x fib T v y q :=
  liveHash_off_actual sites roots cb ok x r fib T v y q (fun m => plain_ne_secret hq x.1.1 m) hq.1

#print axioms liveHash_off_actual
#print axioms liveHash_off_plain
end
end Alias29.Shortage.Replay
