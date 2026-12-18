import Uniform2754PairedLowSparseEq
import Uniform2754PairedLowStarts
import Uniform2754PairedLowQuick5W1
import Uniform2754PairedLowQuick5W2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem fifth (k : Fin 3) : LowRow.Upper k 5 (direct k.val 5) := by
  fin_cases k
  · exact JoinedPrices.fifth
  · apply LowRow.byTape _ 8
    rw [←Tape.P1.totalEq]
    exact Tape.quick5W1
  · apply LowRow.byTape _ 8
    rw [←Tape.P1.totalEq]
    exact Tape.quick5W2

def Later := ∀ (k : Fin 3) (q : ℕ), 6 ≤ q → q ≤ 28 →
  LowRow.Upper k q (direct k.val q)
def LaterCovers := ∀ (k : Fin 3) (q : ℕ), 6 ≤ q → q ≤ 28 →
  Covers k q (startsAt k.val q)

theorem later (h : LaterCovers) : Later := by
  intro k q a b
  apply viaFirst (h k q a b)
  have e := startsFit k ⟨q-1,by omega⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using e

theorem certifyLater (h : Later) : LowRow.Certified direct := by
  apply extend
  intro k i a
  by_cases t : i.val+1=5
  · rw [t]; exact fifth k
  exact h k _ (by have := a.1; omega) (by omega)

theorem directLedger {b c e : ℚ} (h : Later)
    (lo : Ledger2754.charge (smallBill deepRate) ≤ 3089 + b)
    (hi : Ledger2754.charge (largeBill (during deepRate)) ≤ 1136 + c)
    (both : Ledger2754.charge (largeBill (during bothRate)) ≤ 86 + e)
    (ab : 161387045/10^6 + b ≤ 332225862/10^5)
    (ce : c+e ≤ 1876999989999/10^9) :
    Ledger2754.Fits (1246946815/10^6 - (b+c+e)) := by
  have p := directBound (certifyLater h)
  have r := Ledger2754.flexible ⟨by linarith only [p],lo,hi,both⟩ ab ce
  convert r using 1 <;> ring
#print axioms fifth
#print axioms directLedger
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
