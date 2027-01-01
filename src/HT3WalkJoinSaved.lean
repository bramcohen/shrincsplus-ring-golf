import Top2752ScanDown

/-! Statement and proofs; built by the lead before landing.

A join batch keeps the saved signer link. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_saved {b : Word} {T : Leaves} {j : Nat} {s t : MachineState} {H' : Heap}
    {cost : ExecCost} {ra : Word} (lo : 2 ≤ j) (hj : j < 412)
    (jo : JoinBatchOut b T j s t H' cost) (sv : TopCall.Saved s ra) : TopCall.Saved t ra :=
  ⟨(jo.regs .x3 (by decide)).trans sv.ctrl, (jo.mem _ (kept_link lo hj)).trans sv.link⟩

#print axioms join_saved
end Alias29.U2752.Top.Mem
