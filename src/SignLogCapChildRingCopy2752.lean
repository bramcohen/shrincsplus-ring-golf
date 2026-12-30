import SignLogCapChildRingRows2752
import SignLogCapChildCopiedFields2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open Stores.Owner.LogRows.Installed (CopyBounds)

theorem guardCapacity (p : Fin 4) : OwnerFinish.capacity p 1 = 2^121 * 135 := by
  fin_cases p <;> rfl

theorem copyBounds (p : Fin 4) {h : Hash} (out : Descent h d 44 s t) :
    CopyBounds p t := by
  constructor
  · rw [guardCapacity]
    exact out.guard rfl
  · intro i hi
    have cap := OwnerFinish.mark_capacity p ⟨2+i,by omega⟩
    change OwnerFinish.capacity p (2+(2+i)) = _ at cap
    rw [show 4+i = 2+(2+i) by omega,cap]
    have path := out.sibling (2+i) (by omega) (by omega)
    have loc : dest (2+i+1) = Row2.src 8288 i := by
      unfold dest
      rw [show 8192+32*(2+i+1) = 8288+32*i by omega]
      rfl
    unfold Stored at path
    rw [loc,radix,if_neg (by omega)] at path
    exact path

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
