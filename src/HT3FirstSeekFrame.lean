import HT3WorkspaceFrame
import HT3FirstEntry2752
import HT3FirstParentFrame

namespace Alias29.U2752.HT3.Launch
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
theorem CallerFrame.of_entry {t u : MachineState} (above : FirstEntry.AboveRecord t u)
    (below : FirstEntry.BelowHeap t u) : CallerFrame t u := by
  intro q b
  unfold CallerAddr at b
  rcases b with low | mid | high
  · exact below q (.inl low)
  · exact below q (.inr ⟨mid.1, by omega⟩)
  · exact above q (by omega)
end
section
theorem CallerFrame.firstSeek {t u w : MachineState} (above : FirstEntry.AboveRecord t u)
    (below : FirstEntry.BelowHeap t u) (parent : FirstEntry.Parent u w) : CallerFrame t w :=
  (CallerFrame.of_entry above below).trans (CallerFrame.firstParent parent)
end
#print axioms CallerFrame.firstSeek
end Alias29.U2752.HT3.Launch
