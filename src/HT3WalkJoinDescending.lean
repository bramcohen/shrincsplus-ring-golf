import Top2752ScanDown

/-! Statement and proofs; built by the lead before landing.

A join batch keeps the descending frames below it. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_descending {b : Word} {T : Leaves} {A H H' : Heap} {j : Nat} {s t : MachineState}
    {cost : ExecCost} (lo : 2 ≤ j) (hj : j < 412) (d : Descending s A H j)
    (jo : JoinBatchOut b T j s t H' cost) (ch : Completed H j H') :
    Descending t A H' (j - 1) :=
  d.advance lo ch fun _ hk kj p hp => jo.mem p (kept_own lo hj hk kj hp)

#print axioms join_descending
end Alias29.U2752.Top.Mem
