import LeafFoldCost
namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
def chainPrice (m : Mode) (d : Fin 22) : Nat × Nat :=
 if hd : d.val < 13 then
  ((leftCost m + 22)*last d.val + (leftCost m + 10),
   (leftCost m + 24)*last d.val + (leftCost m + 13))
 else
  let p := Fold.price ⟨d.val - 13, by omega⟩
  let extra := 43 * leftCost m
  (p.1 + extra, p.2 + extra)
structure Complete (m : Mode) (s t : MachineState) (f d : Nat) : Prop where
 pc : t.pc = if d+1 < 22 then m.chain else m.tailPC
 digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
 ptr : Pointers m t (index f (d+1) 0)
 regs : RegsPreserved Fold.modified s t
 lo : t.getMem (endpointAddr d) = t.getReg .x13
 mid : t.getMem (endpointAddr d + 8) = t.getReg .x14
 hi : t.getMem (endpointAddr d + 16) = t.getReg .x15
 frame : ∀ a, Outside m a → a ≠ endpointAddr d → a ≠ endpointAddr d + 8 →
  a ≠ endpointAddr d + 16 → t.getMem a = s.getMem a
end Alias29.U2752.LeafMark
