import SignHT3SavedSource
import SignLogHT3WalkRecords2752

/-! Read the selected original HT3 roots before copying. See SignLogSelectedCells2752. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.HT3Walk
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
def OccupiedValues (t : MachineState) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j < 824 → ∀ p, InList t j p →
    (TopTokens.child (t.getMem p) (t.getMem (p+8))).toNat < 131 * 2^120 ∧
    (412 ≤ j → (extractWord32 (t.getMem (p+16)) 0).toNat < 5)

def SelectedCells (t : MachineState) : Prop :=
  ∀ i : ℕ, 2 ≤ i → i < 824 →
    (∃ x, SourceLabel t i x) ∧
    (412 ≤ i → (extractWord32 (t.getMem (SaveTop.source t i + 16)) 0).toNat < 5)

theorem cells_of_lists {t : MachineState} (lists : Lists t) (records : Alias29.U2752.SignerLog.HT3Walk.Records t)
    (left : InList t 2 (t.getReg .x17)) (right : InList t 3 (t.getReg .x18))
    (values : OccupiedValues t) : SelectedCells t := by
  intro i lo hi
  have mem := source_mem records left right i lo hi
  obtain ⟨bound, small⟩ := values i lo hi _ mem
  exact ⟨⟨_, mem.source lists lo hi, bound, rfl⟩, small⟩

theorem roots_of_cells {t : MachineState} (cells : SelectedCells t) : ∃ c, Roots t c := by
  have build : ∀ n i : ℕ, 824 - i = n → 2 ≤ i → i < 824 → ∃ v, Original t i v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i eq lo hi
      obtain ⟨⟨x, label⟩, small⟩ := cells i lo hi
      by_cases tip : 412 ≤ i
      · refine ⟨.low x (extractWord32 (t.getMem (SaveTop.source t i + 16)) 0).toNat, ?_⟩
        rw [Original]
        exact ⟨label, tip, hi, small tip, rfl⟩
      obtain ⟨a, left⟩ := ih (824-2*i) (by omega) (2*i) rfl (by omega) (by omega)
      obtain ⟨b, right⟩ := ih (824-(2*i+1)) (by omega) (2*i+1) rfl (by omega) (by omega)
      refine ⟨.up x a b, ?_⟩
      rw [Original]
      exact ⟨label, lo, Nat.lt_of_not_ge tip, left, right⟩
  obtain ⟨l, hl⟩ := build _ 2 rfl le_rfl (by omega)
  obtain ⟨r, hr⟩ := build _ 3 rfl (by omega) (by omega)
  exact ⟨(l,r), hl, hr⟩

#print axioms cells_of_lists
#print axioms roots_of_cells
end Alias29.U2752.Signer.Scan.HT3.Opening
