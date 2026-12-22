import Uniform2754IncompleteForestRoom
import Uniform2754IncompleteForestSamples
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

open Forest

def safeBase (L b e cap : ℕ) := (totalWeight L b (ratesAt e) + 1)^cap + 1

theorem nodeFromTable {L b c e cap : ℕ} {gap : ℤ} {A : ScanCache}
    (hb : b ≤ 10) (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (hg : 0 ≤ gap) (hc : c ≤ cap)
    (check : ScanTable L b gap (ratesAt e) (safeBase L b e cap) cap A) (r : ℕ) :
    let x := safeBase L b e cap
    nodeBill L b c r gap e =
      ((A c 0 true (gap.toNat+1) / x^r % x : ℕ) : ℚ) / (2^64)^r := by
  have room : forestWord L b c gap e 1 < safeBase L b e cap :=
    packedRoom (w:=ratesAt e) hc (Nat.lt_succ_self _) _ _ _
  dsimp only
  rw [readNode hb he _ _ _ _ room,scanValue hg hc check]

#print axioms nodeFromTable
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
