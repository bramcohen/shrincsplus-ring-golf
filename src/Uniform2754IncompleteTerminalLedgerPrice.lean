import Uniform2754IncompleteTerminalLedgerSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
namespace Ledger
variable (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (S U : Finset (Fin n))

def early := c.first.arrivals
def late := c.centers ∪ c.last.arrivals

def prices :=
  (if B = 36 then wordBits p U 0 ∅ c.early c.first.runs else centerPrice (p 0) c.centers U) *
    wordBits p U (40-B) c.centers c.last.arrivals c.last.runs

def repairFees :=
  (if B = 36 then rowFee p c.first.repairs U c.first.shape else 1) *
    rowFee p c.last.repairs U c.last.shape

def staticFee := c.prices p B U * c.repairFees p B U

def firstPrice :=
  if B = 36 then maskPrice c.early c.first.runs else 1

def lastPrice := maskPrice c.late c.last.runs

theorem staticNN : 0 ≤ c.staticFee p B U := by
  apply mul_nonneg
  · unfold prices
    apply mul_nonneg _ (wordBitsNN ..)
    split
    · exact wordBitsNN ..
    rw [centerPowers]
    positivity
  unfold repairFees
  apply mul_nonneg _ (rowFeeNN ..)
  split
  · exact rowFeeNN ..
  exact zero_le_one

theorem totalEq : c.total p B S U =
    c.firstPrice B * (c.lastPrice * (c.staticFee p B U *
      tailBill (seedAt p B) c.survivors (c.freshSet B S) U)) := by
  simp only [total,lastBill,Entry.bill,runBill,firstPrice,lastPrice,staticFee,prices,
    repairFees,early,late,survivors,freshSet,empty_union]
  split <;> ring

#print axioms totalEq
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
