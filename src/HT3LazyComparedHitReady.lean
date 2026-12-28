import HT3LazyComparedHitPair

/-! Statement and proofs; built by the lead before landing.

A comparison whose labels agree, at a frame that is an empty parent with valid spans for both labels,
leaves the table call ready: the sibling pair of the comparison feeds the preparation. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z : MachineState} {j : Nat} {l r up dest : Word} {p : Nat}

theorem Compared.hit_ready (c : Compared m v z j l r)
    (hit : TopSeek.label v r = TopSeek.label v l) (e : EmptyParent v (addr j) up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16) : TopHash.PairReady z :=
  (e.prepare (c.hit_pair hit) left right).1

#print axioms Compared.hit_ready
end Alias29.U2752.HT3.Launch.Group
