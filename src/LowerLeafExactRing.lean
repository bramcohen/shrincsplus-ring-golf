import LowerLeafExact
import SignRingRun2752

/-! Keep the two projections of an exact lower signer trace together.
The instruction count also bounds how much interpreter fuel is used. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.RingRows (Run)
set_option autoImplicit false

variable {h : Hash} {s t : MachineState} {k c b : Nat}

theorem Exact.ring (r : Exact h s t k c b) : Run h s t b := by
  induction r with
  | steps x => exact .steps x
  | hash op mode valid one => exact .hash op mode valid one
  | trans _ _ a b => exact a.trans b

theorem Exact.le_cycles (r : Exact h s t k c b) : k ≤ c := by
  induction r with
  | steps x => exact x.le_cycles
  | hash => decide
  | trans _ _ a b => exact Nat.add_le_add a b

#print axioms Exact.ring
#print axioms Exact.le_cycles
end Alias29.U2752.LowerLeaf
