import Uniform2754ChainBinsSparse
import Mathlib.Tactic.Eval
namespace Uniform2754.Small.Digits.Generator
open Short2755.Primary.RootGame.Alias29 Reentry Reentry.Paired.ChainHistory Reentry.ChainBins Reentry.ChainBins.Spill Contacts
open Packed.Dense
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000
def params (u b : ℕ) (c : Kind) :=
 (choices u b c).map fun q =>
  let a := q.run.atom 2
  (a.lo,a.hi,a.visit,factors c q (bundleCount c))
end Uniform2754.Small.Digits.Generator
