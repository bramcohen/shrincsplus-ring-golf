import SignStoreRingLoop

/-! Compare the ring metadata inputs and their position recurrence.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure SameInputs (s t : MachineState) : Prop where
  packedPos : t.getMem 4320 = s.getMem 4320
  bitsWord : t.getMem 4360 = s.getMem 4360
  row : t.getMem 4368 = s.getMem 4368
  height : t.getMem 4376 = s.getMem 4376
  caps : ∀ i, i < 46 → t.getByte (capAt i) = s.getByte (capAt i)
  digits : ∀ i, i < 46 → t.getByte (digitAt i) = s.getByte (digitAt i)

variable {s t : MachineState}

theorem SameInputs.header_eq (eq : SameInputs s t) : header t = header s := by
  rw [header,header,eq.packedPos]

theorem SameInputs.bits_eq (eq : SameInputs s t) (i : ℕ) : bits t i = bits s i := by
  induction i with
  | zero => exact eq.bitsWord
  | succ i ih => rw [bits,bits,ih]

theorem SameInputs.position_eq (eq : SameInputs s t) (i : ℕ) :
    position t i = position s i := by
  induction i with
  | zero => exact eq.row
  | succ i ih => rw [position,position,ih,eq.bits_eq]

#print axioms SameInputs.header_eq
#print axioms SameInputs.bits_eq
#print axioms SameInputs.position_eq
end Alias29.U2752.Signer.Scan.Stores.RingMeta
