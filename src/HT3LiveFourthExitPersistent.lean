import HT3LiveExitRegs
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, every persistent register of the first entry is as before the entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_persistent {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) :
    ∀ i ∈ FirstEntry.persistent, x.getReg i = v.getReg i :=
  fun i hi => (out.live_regs i (List.mem_cons_of_mem _ hi)).trans
    (e.regs i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))

#print axioms FreshEntry.fourth_exit_persistent
end Alias29.U2752.HT3.Launch
