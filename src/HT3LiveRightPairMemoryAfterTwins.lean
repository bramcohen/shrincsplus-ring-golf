import HT3LiveRightExitPairMemory
import HT3LiveRightPairMemory

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, memory from 0x94008 up to 0x96018 is as it was before the
entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.pair_memory_after_twins {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    ∀ p : Word, 0x94008 ≤ p.toNat → p.toNat < 0x96018 → x.getMem p = s.getMem p := by
  intro p lo hi
  exact (e.exit_pair_memory out p lo hi).trans (e.pair_memory p lo hi)

#print axioms RightEntry.pair_memory_after_twins
end Alias29.U2752.HT3.Launch
