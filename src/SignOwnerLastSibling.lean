import SignOwnerObservedZero
import SignMenuRecordValue

/-! Statement and proofs; built by the lead before landing.

At the top of the owner path, the selected sibling is read at the index 0 of the observed pairs. If
that pair is the pair of two menu records, the two words of the sibling are the parent of the root
of one of the records as a number, and the number is below the radix bound of a node. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerPath (top)
set_option autoImplicit false

theorem owner_last_value {k : Fin 4} {r : Nat} {s : MachineState} {L R : Word}
    {aL aR : BitVec 256} (c : observed k r s 0 = (L, R))
    (mL : Attached.Route.MenuRecord s L aL) (mR : Attached.Route.MenuRecord s R aR) :
    ∃ a : BitVec 256,
      HT3.value (ownerNode k r (observed k r s) s (top (owner k))).1
          (ownerNode k r (observed k r s) s (top (owner k))).2 = (PathMerge.parent a).toNat ∧
      HT3.value (ownerNode k r (observed k r s) s (top (owner k))).1
          (ownerNode k r (observed k r s) s (top (owner k))).2 < 131 * 2^120 := by
  unfold ownerNode OwnerPath.sibling
  rw [Nat.sub_self, c]
  by_cases hb : OwnerPath.bit r 0 = 0
  · rw [if_pos hb]
    exact ⟨aR, mR.value_eq, mR.value_lt⟩
  · rw [if_neg hb]
    exact ⟨aL, mL.value_eq, mL.value_lt⟩

#print axioms owner_last_value
end Alias29.U2752.Signer.Scan.PathWire
