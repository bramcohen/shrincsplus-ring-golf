import SignLogHT3Path2752

/-! Statement and proofs; built by the lead before landing.

After the HT3 walk, the row word of the attached entry still holds the bitmap row address. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem AttachedEntry.row_after {entry u v : MachineState} {s : MachineState} {h : Hash} {n k : ℕ} {a : BitVec 256}
    {p : Place} (hit : AttachedEntry entry h s u n k a p)
    (out : HT3.Output p.2.2.2.val u v) : v.getMem 0x1910 = Bitmap.addr3 p := by
  rw [out.frame 0x1910 (by unfold HT3.Protected; decide)]
  exact hit.row

#print axioms AttachedEntry.row_after
end Alias29.U2752.SignerLog.Scan
