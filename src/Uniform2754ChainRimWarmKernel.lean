import Uniform2754ChainRimWarmLift
import Uniform2754SmallWide
import Uniform2754OrdinaryHistoryProbePickBandsMatrix
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Alias29ContactsPairRankProbe
import Uniform2754ChainRimAction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Uniform2754ChainRimDominates
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Uniform2754ChainRimCross
import Uniform2754ChainRimLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
def kernel (t s R n H c : ℕ) (cs : List Assignment.Block) (D j : ℕ) : ℚ :=
 ((D.factorial * R.descFactorial s : ℕ):ℚ) * Assignment.aggregate cs (fun a k =>
  if a=D then Signed.mix (sleepers t (n-(D+s)) (H-k-s)) (ChainRim.price c) j else 0)
def cost (ctx : Context) (s D j : ℕ) :=
 kernel (ctx.dark-(ctx.common+ctx.extra)) s ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks D j
