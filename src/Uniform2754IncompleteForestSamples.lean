import Uniform2754IncompleteForestRead
import Uniform2754IncompleteForestMemo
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

def ratesAt (e : ℕ) (i : Spot) := _root_.Uniform2754.GridCalc.weight e i.1

theorem scanValue {L b c e cap x : ℕ} {gap : ℤ} {A : ScanCache}
    (hg : 0 ≤ gap) (hc : c ≤ cap) (ok : ScanTable L b gap (ratesAt e) x cap A) :
    forestWord L b c gap e x = A c 0 true (gap.toNat+1) := by
  rw [forestWord,firstOffset _ _ _ hg]
  exact ok.reads c hc 0 true _ (.inl ⟨rfl,le_rfl⟩)

theorem nodeFromScans {L b c e cap x : ℕ} {gap : ℤ} {A B : ScanCache}
    (hb : b ≤ 10) (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (hg : 0 ≤ gap) (hc : c ≤ cap)
    (unit : ScanTable L b gap (ratesAt e) 1 cap A)
    (values : ScanTable L b gap (ratesAt e) x cap B)
    (room : A c 0 true (gap.toNat+1) < x) (r : ℕ) :
    nodeBill L b c r gap e =
      ((B c 0 true (gap.toNat+1) / x^r % x : ℕ) : ℚ) / (2^64)^r := by
  rw [←scanValue hg hc unit] at room
  rw [readNode hb he _ _ _ _ room,scanValue hg hc values]

#print axioms nodeFromScans
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
