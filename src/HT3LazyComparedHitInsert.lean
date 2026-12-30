import HT3LazyComparedHitReady
import HT3LazyComparedHitTable
import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

A comparison whose two labels agree, followed by the empty-parent insertion, runs the matched handler for a fixed number of steps and returns to the resume point. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {v z : MachineState} {j : Nat} {l r up dest : Word} {p : Nat}

theorem Compared.hit_insert (c : Compared m v z j l r) (h : Hash)
    (hit : TopSeek.label v r = TopSeek.label v l) (e : EmptyParent v (addr j) up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16) :
    ∃ u, Runs m h z u 47 194 1 ∧ u.pc = loc (seek m) 18 ∧
      Matched.Inserted (LeafAll.caller m) z u (parentAnswer h z) 0 p := by
  have b := c.hit_pair hit
  exact insert_empty b.pc b.mode (c.hit_ready hit e left right) (c.hit_table hit e left right) h

#print axioms Compared.hit_insert
end Alias29.U2752.HT3.Launch.Group
