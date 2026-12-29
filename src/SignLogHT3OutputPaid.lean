import SignLogHT3Path2752

/-! Statement and proofs; built by the lead before landing.

After the HT3 walk, the paid count of the attached entry still adds up to 26 with the remaining slots. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem AttachedEntry.paid_after {entry u v : MachineState} {s : MachineState} {h : Hash} {n k : ℕ} {a : BitVec 256}
    {p : Place} (hit : AttachedEntry entry h s u n k a p)
    (out : HT3.Output p.2.2.2.val u v) : (v.getMem 0x18d8).toNat + k = 26 := by
  rw [out.frame 0x18d8 (by unfold HT3.Protected; decide)]
  exact hit.paid

/-- The capped reading (`AttachedEntry` at slot argument `k + 11`, `SignLogAttached2752`). -/
theorem AttachedEntry.paid_after_cap {entry u v : MachineState} {s : MachineState} {h : Hash}
    {n k : ℕ} {a : BitVec 256} {p : Place} (hit : AttachedEntry entry h s u n (k+11) a p)
    (out : HT3.Output p.2.2.2.val u v) : (v.getMem 0x18d8).toNat + k = 15 := by
  have := hit.paid_after out
  omega

#print axioms AttachedEntry.paid_after
#print axioms AttachedEntry.paid_after_cap
end Alias29.U2752.SignerLog.Scan
