import HT3LiveTipTriple

/-! Statement and proofs; built by the lead before landing.

At a seek state on frame j, an offset-40 word equal to the truncated triple buffer address, which survives
truncation, gives the triple word of the table as the triple buffer address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false

variable {m : Mode} {s u : MachineState} {w : List Word} {j : Nat}

theorem live_tip_triple_exact (a : Seeking m s u w j)
    (word : TopSeek.word u (addr j) 40 = ((buf j).truncate 32).zeroExtend 64)
    (round : ((buf j).truncate 32).zeroExtend 64 = buf j) : TopHash.triple u = buf j := by
  rw [TopHash.triple,a.frame]
  exact word.trans round

#print axioms live_tip_triple_exact
end Alias29.U2752.HT3.Launch.Group
