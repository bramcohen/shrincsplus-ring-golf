import HT3WalkOccupiedOfNodes
import HT3WalkFinishedJoinNodes
import HT3WalkFinishedTipNodes

/-! Statement and proofs; built by the lead before landing.

Once every frame above the root is finished, every occupied record decodes a child below the radix and every tip record has a nonce below five. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
set_option autoImplicit false

theorem finished_occupied {s : MachineState} {H : Alias29.U2752.Top.Heap}
    (fin : Alias29.U2752.Top.Mem.FinishedFrames s H 1) :
    ∀ j : ℕ, 2 ≤ j → j < 824 → ∀ p, InList s j p →
      (Alias29.U2752.Signer.TopTokens.child (s.getMem p) (s.getMem (p+8))).toNat < 131 * 2^120 ∧
      (412 ≤ j → (extractWord32 (s.getMem (p+16)) 0).toNat < 5) :=
  occupied_values_of_nodes (fun j => (H j).es)
    (fun j => if 412 ≤ j then 5 else 2 * Alias29.U2752.HT3.Frames.capacity j)
    (Alias29.U2752.Top.Mem.finished_join_nodes fin)
    (Alias29.U2752.Top.Mem.finished_tip_nodes fin)

#print axioms finished_occupied
end Alias29.U2752.SignerLog.HT3Walk
