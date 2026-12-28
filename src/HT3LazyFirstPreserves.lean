import HT3LaunchLazyResult2752
import HT3LaunchGroupJoin2752

/-! Statement and proofs; built by the lead before landing.

The words below the original start word of the output, above the fixed low area and outside the two
parent writes are unchanged by the pair call. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.keep_below_start (b : Returned m h s u t v z a w n p i) (q : Word)
    (lo : 0x2060 ≤ q.toNat) (below : q.toNat < (word u (addr a.j) 0).toNat)
    (ne : q ∉ parentWrites a.j) : z.getMem q = u.getMem q := by
  simp only [parentWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  exact b.keep q ne.1 ne.2 (.inr lo) (.inl below)

#print axioms Returned.keep_below_start
end Alias29.U2752.HT3.Launch.Group.Lazy
