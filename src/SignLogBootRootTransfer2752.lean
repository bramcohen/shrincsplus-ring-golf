import SignLogA5BootGoal2752
import SignLogIndexedBootProof2752

/-! Transfer the selected records at a common saved state.
See SignLogPhysicalBoot2752.md. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {t u s : MachineState} {i : ℕ} {x : Node} {v : VT}

theorem SourceLabel.sameSave (lab : SourceLabel t i x)
    (a : SavedPath.Data t s) (b : SavedPath.Data u s)
    (valid : SaveTop.Source (SaveTop.source u i)) (lo : 2 ≤ i) (hi : i < 824) :
    SourceLabel u i x := by
  have l := (b.saved i lo hi).low.symm.trans (a.saved i lo hi).low
  have r := (b.saved i lo hi).high.symm.trans (a.saved i lo hi).high
  simp only [MachineState.getMem_setPC] at l r
  refine ⟨valid,lab.bound,?_⟩
  rw [l,r]
  exact lab.read

theorem Original.sameSave (orig : Original t i v)
    (a : SavedPath.Data t s) (b : SavedPath.Data u s)
    (valid : ∀ j, 2 ≤ j → j < 824 → SaveTop.Source (SaveTop.source u j)) :
    Original u i v := by
  induction v generalizing i with
  | low x n =>
    rw [Original] at orig ⊢
    obtain ⟨lab,lo,hi,bound,nonce⟩ := orig
    have l : 2 ≤ i := by omega
    have eq := ((b.saved i l hi).leaf lo).symm.trans ((a.saved i l hi).leaf lo)
    simp only [MachineState.getMem_setPC] at eq
    exact ⟨lab.sameSave a b (valid i l hi) l hi,lo,hi,bound,by rw [eq]; exact nonce⟩
  | up x l r ihl ihr =>
    rw [Original] at orig ⊢
    obtain ⟨lab,lo,hi,left,right⟩ := orig
    have h : i < 824 := by omega
    exact ⟨lab.sameSave a b (valid i lo h) lo h,lo,hi,ihl left,ihr right⟩

theorem Roots.sameSave {c : VT × VT} (roots : Roots t c)
    (a : SavedPath.Data t s) (b : SavedPath.Data u s)
    (valid : ∀ j, 2 ≤ j → j < 824 → SaveTop.Source (SaveTop.source u j)) :
    Roots u c :=
  ⟨roots.left.sameSave a b valid,roots.right.sameSave a b valid⟩

theorem Roots.smallPair {c : VT × VT} (roots : Roots t c) :
    (chosenPair t).1.toNat < 131 * 2^120 ∧ (chosenPair t).2.toNat < 131 * 2^120 := by
  have pair : chosenPair t = (c.1.val,c.2.val) := by
    rw [chosenPair,roots.selected.left,roots.selected.right]
    exact Prod.ext roots.left.label.read roots.right.label.read
  rw [pair]
  exact ⟨roots.left.label.bound,roots.right.label.bound⟩

#print axioms SourceLabel.sameSave
#print axioms Original.sameSave
#print axioms Roots.sameSave
#print axioms Roots.smallPair
end Alias29.U2752.Signer.Scan.HT3.Opening
