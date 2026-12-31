import RootGameMean
import Outer
import Bucket
namespace Short2755.Primary.RootGame
open Windows Credit Coverage RateAudit Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
def terminalCost {I : Type} (n : I → ℕ) (w : Row) (z : I → ℚ) (i : I) :=
 if w.cap < n i then (1:ℚ) else 2*(n i : ℚ)*z i
structure TerminalCount {I : Type} [Fintype I] (μ : Law I) (q : ℕ) where
 n : I → ℕ
 bounded : ∀ i, n i ≤ q
 bound : ∀ {w : Row}, OK .equal w → ∀ z : I → ℚ,
  μ.ev (fun i => (z i)^2) ≤ w.second → w.lo ≤ q → q ≤ w.hi →
  μ.ev (terminalCost n w z) ≤ q*early131 w
structure Trial (I : Type) [Fintype I] (q : ℕ) where
 tape : Tape I
 light : I → ℚ
 extra : I → ℚ
 weak : I → ℚ
 dead : I → ℚ
 weakMean : tape.ev weak ≤ 3*Alt131.c/2^24
 deadMean : tape.ev dead ≤ 1/2^160
 count : TerminalCount tape.toLaw q
 earlyScore : I → ℚ
variable {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
def main (i : I) :=
 floorQ*q + (1-(1-(a.tape.mx i-floorQ))^q) + (q:ℚ)*a.weak i + 2*a.dead i
end
end Short2755.Primary.RootGame
