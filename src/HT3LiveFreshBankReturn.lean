import HT3LiveSaveBankRead
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

After a fresh entry and a scan that reads every word but the frame as before, every word of the retained bank
is as it was before the entry. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem fresh_bank_return {m : Mode} {h : Hash} {u t v : MachineState} {j : Nat} {d : Word}
    {a : BitVec 256} (e : FreshEntry m h u t (Frames.addr j) d a) (lo : 1 ≤ j) (hi : j < 824)
    (space : slotOK d) (read : ∀ q, q ≠ Frames.addr j → v.getMem q = t.getMem q) :
    ∀ q, Retained.Bank q → v.getMem q = u.getMem q := by
  intro q bank
  have top := (frame_bounds (j := j) lo hi).2
  have low := bank.1
  have ne : q ≠ Frames.addr j := by
    rintro rfl
    omega
  exact (read q ne).trans (save_bank_read space e.keep q bank)

#print axioms fresh_bank_return
end Alias29.U2752.HT3.Launch.Group
