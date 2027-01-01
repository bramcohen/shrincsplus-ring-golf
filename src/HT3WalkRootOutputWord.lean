import Top2752ScanRetry

/-! Statement and proofs; built by the lead before landing.

A root visit keeps the start/end and step/cursor words that hold the output
fields of every other frame. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr capacity)
set_option autoImplicit false

theorem root_output_word {s u : MachineState} {i off : Nat}
    (mem : ∀ p, ¬ Touch rootShapes.1 p → ¬ Touch rootShapes.2 p → p ≠ frameAt 1 24 →
      u.getMem p = s.getMem p)
    (hi : i < 824) (ho : off = 48 ∨ off = 56) :
    u.getMem (frameAt i off) = s.getMem (frameAt i off) := by
  refine mem _ (output_untouched root_kids.wl hi ho) (output_untouched root_kids.wr hi ho) ?_
  intro e
  have eq := congrArg BitVec.toNat e
  rw [frame_nat hi (by omega), frame_nat (by decide : 1 < 824) (by decide)] at eq
  omega

#print axioms root_output_word
end Alias29.U2752.Top.Mem
