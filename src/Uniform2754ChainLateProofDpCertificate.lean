import Uniform2754ChainLateProofDpCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows

/-- A checked row retains the keys used by the kernel in its proof. -/
structure Receipt where
  date : Fin 44
  width : Fin 3
  load : Fin 28
  weights : List ℕ
  ticks : ℕ
  valid : checkDpRow date width load weights ticks = true

abbrev Receipts := Fin 44 → Fin 3 → Fin 28 → Option Receipt

def receiptMatches (rows : Receipts) (j : Fin 44) (k : Fin 3) (i : Fin 28) : Bool :=
  match rows j k i with
  | none => false
  | some r => decide (r.date = j ∧ r.width = k ∧ r.load = i)

def CompleteReceipts (rows : Receipts) : Prop :=
  ∀ (j : Fin 44) (k : Fin 3) (i : Fin 28),
    32 ≤ j.val → 3 ≤ i.val+1 → j.val < 40 →
      (if j.val ≤ 34 then 10 else if j.val = 35 then 9 else 11) ≤ i.val+1 →
      receiptMatches rows j k i = true

instance (rows : Receipts) : Decidable (CompleteReceipts rows) := by
  unfold CompleteReceipts
  infer_instance

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
