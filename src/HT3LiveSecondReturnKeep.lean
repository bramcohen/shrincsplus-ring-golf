import HT3LaunchEmptyRead2752
import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

The first parent insertion after the second pair keeps every word that is safe for the fourth seek, apart
from the frame of the parent and the four words of the new record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_keep {m : Mode} {h : Hash} {s v t u : MachineState} {a : BitVec 256}
    {base : Word} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : Matched.Inserted base t u a 0 1) (q : Word) (safe : fourthSafe q)
    (ne : q ≠ Frames.addr 257) (far : q.toNat < 0x48f7f8 ∨ 0x48f818 ≤ q.toNat) :
    u.getMem q = v.getMem q := by
  have e := read_empty out tab.slot b.left b.right tab.ready.nodeFrame.lo
  have d : (0x48f7f8 : Word).toNat = 0x48f7f8 := by decide +kernel
  have far' : q.toNat < (0x48f7f8 : Word).toNat ∨ (0x48f7f8 : Word).toNat + 32 ≤ q.toNat := by
    rw [d]; omega
  exact (e.keep q (by rw [b.frame]; exact ne) safe.1 far').trans (b.keep q safe)

#print axioms SecondPair.inserted_keep
end Alias29.U2752.HT3.Launch
