import HT3LiveAppendPersistentRegs
import HT3LiveFirstPairPersistent
import HT3LiveFirstPairKept
import HT3LiveRightPairMemoryAfterTwins

/-! Statement and proofs; built by the lead before landing.

A sibling pair after the twin scan of a right entry keeps the persistent registers and the pair memory of the
right tip state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.first_pair_safe {m : Mode} {s t u x w : MachineState} {a : BitVec 256} {base l r : Word}
    (tip : RightTip m s t) (saved : TopHash.Saved t u a 0 0 1) (e : RightEntry m s u a)
    (out : TopTwins.Exit u x 0 base) (b : SiblingPair m x w (Frames.addr 256) l r) :
    PairKept s w := by
  have regs := Group.append_persistent_regs (n := 0) tip.kept saved
  have persistent := fun i (hi : i ∈ FirstEntry.persistent) =>
    regs i (List.mem_cons_of_mem _ hi)
  exact b.first_pair_kept (b.first_pair_persistent out persistent) (e.pair_memory_after_twins out)

#print axioms SiblingPair.first_pair_safe
end Alias29.U2752.HT3.Launch
