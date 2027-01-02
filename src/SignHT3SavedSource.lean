import SignHT3OpenPath
import SignSavedPath

/-! Read the selected subtrees in their original record lists. The
signer's saved copy can then supply the HT3 opening invariant. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

/-- The source address follows the original pointers, starting at
x17 and x18. Only the label and third word of each record are read. -/
structure SourceLabel (tree : MachineState) (i : ℕ) (x : Node) : Prop where
  valid : SaveTop.Source (SaveTop.source tree i)
  bound : x.toNat < 131 * 2^120
  read : TopTokens.child (tree.getMem (SaveTop.source tree i))
    (tree.getMem (SaveTop.source tree i + 8)) = x

def Original (tree : MachineState) (i : ℕ) : VT → Prop
  | .low x n => SourceLabel tree i x ∧ 412 ≤ i ∧ i < 824 ∧ n < 5 ∧
      (extractWord32 (tree.getMem (SaveTop.source tree i + 16)) 0).toNat = n
  | .up x a b => SourceLabel tree i x ∧ 2 ≤ i ∧ i < 412 ∧
      Original tree (2*i) a ∧ Original tree (2*i+1) b

structure Roots (tree : MachineState) (c : VT × VT) : Prop where
  left : Original tree 2 c.1
  right : Original tree 3 c.2

variable {tree s entry : MachineState} {i : ℕ} {x : Node} {v : VT} {c : VT × VT}
  {S : OpenScan} {t : Top2752 S.toScan}

theorem Original.label (a : Original tree i v) : SourceLabel tree i v.val := by
  cases v <;> rw [Original] at a <;> exact a.1

private theorem Roots.original (r : Roots tree c) (i : ℕ) (lo : 2 ≤ i) (hi : i < 824) :
    ∃ v, Original tree i v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases two : i = 2
    · subst i; exact ⟨_, r.left⟩
    by_cases three : i = 3
    · subst i; exact ⟨_, r.right⟩
    obtain ⟨v, e⟩ := ih (i/2) (by omega) (by omega) (by omega)
    cases v with
    | low x n => rw [Original] at e; have := e.2.1; omega
    | up x a b =>
      rw [Original] at e
      obtain ⟨_, _, _, l, r⟩ := e
      rcases show 2 * (i/2) = i ∨ 2 * (i/2) + 1 = i by omega with left | right
      · exact ⟨a, left ▸ l⟩
      · exact ⟨b, right ▸ r⟩

theorem Roots.selected (r : Roots tree c) : SaveTop.Selected tree (SaveTop.source tree) := by
  apply SaveTop.selected
  intro i lo hi
  obtain ⟨_, node⟩ := r.original i lo hi
  exact node.label.valid

theorem Roots.pair (r : Roots tree (S.chosen t.out)) : chosenPair tree = S.pair t.out := by
  rw [S.pair_chosen, chosenPair, r.selected.left, r.selected.right]
  exact Prod.ext r.left.label.read r.right.label.read

/-- The only further startup obligations are the state pointer and
the ordinary loader frame, including the empty count workspace. -/
theorem Roots.chosen (r : Roots tree (S.chosen t.out))
    (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = entry.getMem a) :
    Scan.Chosen entry (TopTokens.mark (S.pair t.out)) tree :=
  ⟨state, r.selected.valid, congrArg TopTokens.mark r.pair, frame⟩

theorem SourceLabel.copied (a : SourceLabel tree i x)
    (d : SaveTop.Saved (tree.setPC 0x1018) s (SaveTop.source tree) i) :
    Label s i x := by
  refine ⟨a.bound, ?_⟩
  change value (s.getMem (SaveTop.slot i)) (s.getMem (SaveTop.slot i + 8)) = _
  rw [d.low, d.high, MachineState.getMem_setPC, MachineState.getMem_setPC, ← a.read,
    TopTokens.child, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (tree.getMem (SaveTop.source tree i)).isLt,
    Nat.shiftLeft_eq, Nat.add_comm]
  rfl

/-- Internal links are relocated and the original leaf metadata is
copied verbatim. No equality of the source and destination addresses
is required. -/
theorem Original.placed (a : Original tree i v)
    (saved : ∀ k, 2 ≤ k → k < 824 →
      SaveTop.Saved (tree.setPC 0x1018) s (SaveTop.source tree) k) :
    Placed s i v := by
  induction v generalizing i with
  | low x n =>
    rw [Original] at a
    obtain ⟨lab, lo, hi, bound, nonce⟩ := a
    have d := saved i (by omega) hi
    rw [Placed]
    refine ⟨lab.copied d, lo, hi, bound, ?_⟩
    change (extractWord32 (s.getMem (SaveTop.slot i + 16)) 0).toNat = n
    rw [d.leaf lo]
    exact nonce
  | up x l r ihl ihr =>
    rw [Original] at a
    obtain ⟨lab, lo, hi, left, right⟩ := a
    have d := saved i lo (by omega)
    rw [Placed]
    exact ⟨lab.copied d, lo, hi, (d.links hi).1, (d.links hi).2, ihl left, ihr right⟩

theorem Roots.copied (r : Roots tree c) (d : SavedPath.Data tree s) :
    Copied s c := ⟨r.left.placed d.saved, r.right.placed d.saved⟩

end Alias29.U2752.Signer.Scan.HT3.Opening
