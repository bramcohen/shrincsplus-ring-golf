import SignOwnerReturned
import SignTailSlots

/-! Statement and proofs; built by the lead before landing.

The last verifier group 4 is the HT3 climb. Its repeat `j`, at the path address `first + j`, has as
signer source the top node at the strip index `topCount - 1 - j`: the top strip of the signer is the
reversed group 4. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs)
open PathWire (slot topCount topNode)
set_option autoImplicit false

theorem top_group : ∀ a b : Fin 2,
    topCount ⟨a.val + 2 * b.val, by omega⟩ = PathSlots.count a b 4 ∧
    PathSlots.first a b 4 + PathSlots.count a b 4 = 36 := by
  decide

theorem top_source {p : Place} {s : MachineState} (e : OwnerCodec.Earlier p s) (r : Nat)
    (ps : Pairs) (a b : Fin 2) (hk : PathWire.profile p = ⟨a.val + 2 * b.val, by omega⟩)
    {j : Nat} (hj : j < PathSlots.count a b 4) :
    e.Source r ps ⟨PathSlots.first a b 4 + j, by
        have := (top_group a b).2
        omega⟩
      (topNode p e.topIn (topCount (PathWire.profile p) - 1 - j)) := by
  obtain ⟨cnt, fit⟩ := top_group a b
  rw [← hk] at cnt
  have bound : topCount (PathWire.profile p) - 1 - j < topCount (PathWire.profile p) := by
    omega
  refine .inl ⟨_, bound, ?_, rfl⟩
  apply Fin.ext
  change 35 - (topCount (PathWire.profile p) - 1 - j) = PathSlots.first a b 4 + j
  omega

#print axioms top_group
#print axioms top_source
end Alias29.U2752.Signer.Scan
