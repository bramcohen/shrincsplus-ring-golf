import SignLogCapIssueFrame2752
import SignHT0Return

/-! Every word of the owner failure frame is Away and differs from 0x2008, so the frame
moves across every owner callback (A of the trace spec on bramcohen/w2-installed-grid). -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Outside)
set_option autoImplicit false
set_option maxRecDepth 8000

private theorem away_of {q : Word}
    (b : q.toNat < 0x18f8 ∨ (0x18f8 < q.toNat ∧ q.toNat < 0x2008) ∨
      (0x2008 < q.toNat ∧ q.toNat < 0x4000) ∨ (0x10000 ≤ q.toNat ∧ q.toNat < 0x42000) ∨
      (0x420a8 ≤ q.toNat ∧ q.toNat < 0x100010) ∨ 0x100070 ≤ q.toNat) :
    Signer.Scan.Stores.OwnerOffer.Callback.Away q ∧ q ≠ 0x2008 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · unfold Outside; omega
  · omega
  · omega
  · rintro rfl; revert b; decide
  · rintro rfl; revert b; decide

/-- The frame words are untouched by any callback (A ⊆ Away \ {0x2008}). -/
theorem FrameWord.away {q : Word} (hq : FrameWord q) :
    Signer.Scan.Stores.OwnerOffer.Callback.Away q ∧ q ≠ 0x2008 := by
  rcases hq with (((d|d)|d|(rfl|rfl)|pack)|cell)|reg|rfl|rfl|rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact away_of (by decide)
  · exact away_of (by omega)
  · unfold Signer.Scan.SavedPath.region at d
    exact away_of (by omega)
  · exact away_of (by decide)
  · exact away_of (by decide)
  · have := pack.bounds
    exact away_of (by omega)
  · have := cell.bounds
    exact away_of (by omega)
  · have := history_band reg
    exact away_of (by omega)
  · exact away_of (by decide)
  · exact away_of (by decide)
  · exact away_of (by decide)

#print axioms FrameWord.away
end Alias29.U2752.LogCap
