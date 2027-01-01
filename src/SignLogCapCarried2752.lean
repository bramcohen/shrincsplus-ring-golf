import SignLogCapTree2752

/-! See docs/reduction/SignLogCapCarried2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.OwnerOffer (Entry)
open Lower (children)
open PathWire (words)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {x : Word} {j : ℕ} {v : RowLabel}

theorem bounded_payload (a : Record s x v) (small : v.val < 131 * 2^120) :
    payloadBound s x := by
  unfold payloadBound HT3.value
  simp only [words,a.1,a.2,BitVec.toNat_ofNat]
  omega

theorem Fixed.tree (fixed : Fixed s t) (a : EntryTree s j x) : EntryTree t j x := by
  have extra {q : Word} (e : Entry q) (i : Word) (hi : i.toNat ≤ 16) :
      t.getMem (q+i) = s.getMem (q+i) := by
    apply fixed
    unfold Entry at e
    right; right; right
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have keep {q : Word} (e : Entry q) (small : payloadBound s q) : payloadBound t q := by
    unfold payloadBound words
    rw [fixed q (.inr (.inr (.inr e.1))),extra e 8 (by decide)]
    exact small
  induction a with
  | @leaf q valid small menu data =>
    have atLeaf : Fixed (s.setReg .x17 q) (t.setReg .x17 q) := fun w hw => fixed w hw
    obtain ⟨links,openings⟩ := atLeaf.opening rfl valid menu data
    exact .leaf valid (keep valid small) links openings
  | @join q i valid small _ _ left right =>
    have eq : children t q = children s q := by
      simp only [children,extra valid 16 (by decide)]
    apply EntryTree.join valid (keep valid small)
    · rw [eq]
      exact left
    · rw [eq]
      exact right

end Alias29.U2752.LogHeads.Bucket.Site
