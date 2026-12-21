import Uniform2754ChainLateProofDpCertificate
import Uniform2754ChainLateProofDpTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
noncomputable section

def receiptTicks (rows : Receipts) (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ((rows j k i).map Receipt.ticks).getD 0

def ReceiptMasses (rows : Receipts) : Prop :=
  ∀ j k i r, rows j k i = some r → InitialCovered j k i r.weights

theorem dpFits_of_receipts (rows : Receipts) (complete : CompleteReceipts rows)
    (masses : ReceiptMasses rows) (B : Budget) (alloc : B.proj = receiptTicks rows) :
    DpFits B tableMode := by
  intro j k i row np
  have ok := complete j k i row.1 row.2 np.1 np.2
  unfold receiptMatches at ok
  cases h : rows j k i with
  | none => simp [h] at ok
  | some r =>
    rw [h] at ok
    have keys : r.date = j ∧ r.width = k ∧ r.load = i := of_decide_eq_true ok
    obtain ⟨rfl, rfl, rfl⟩ := keys
    rw [alloc, receiptTicks, h]
    exact verifiedDpRow (masses _ _ _ r h) r.valid

#print axioms dpFits_of_receipts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
