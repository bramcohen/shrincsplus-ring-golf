import HT3LaunchGroupCompare2752
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

The table update after a comparison keeps every word outside the frame start, the frame step word,
the packet region and the destination record. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r dest : Word} {a : BitVec 256} {p : Nat}

theorem Compared.returned_keep (c : Compared m v z j l r) (update : EmptyUpdate z u dest l r a p)
    (q : Word) (ne : q ≠ addr j) (cur : q ≠ addr j + 24)
    (away : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat)
    (far : q.toNat < dest.toNat ∨ dest.toNat + 32 ≤ q.toNat) : u.getMem q = v.getMem q :=
  (update.keep q (by rw [c.frame]; exact ne) away far).trans (c.keep q cur)

#print axioms Compared.returned_keep
end Alias29.U2752.HT3.Launch.Group
