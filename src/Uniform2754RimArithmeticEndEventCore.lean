import Uniform2754RimArithmeticEndLag
import Uniform2754RimArithmeticEndBits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Pool
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

/-- The full selection mask determines the center contribution. A primary
contribution additionally needs just one available side or target slot. -/
abbrev EventKey := List Bool × ℕ × List Bool × Bool

def events (full : List Bool) : ℕ → Pattern → Hist EventKey
  | _, [] => []
  | n, s::p =>
      (if s.2.1 then emit (full,n,bits (s::p),true) else []) ++
      (if s.2.2 then emit (full,n,bits (s::p),false) else []) ++ events full (n+1) p

def eventCost (L : Hist Pattern) :=
  bind L (fun p => events (bits p) 0 p)

def lagHist : Hist Pattern :=
  bind (signedBits 4) (fun s => emit (lag s))

private def eventKey (z : EventKey) := (8 * maskKey z.1 + z.2.1)*2 + z.2.2.2.toNat

/-- Counts for lagged availability are exactly twice the signed cost counts. -/
theorem events_checked :
    compress eventKey (eventCost lagHist) =
    compress eventKey (eventCost costPatterns ++ eventCost costPatterns) := by decide +kernel

#print axioms events_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
