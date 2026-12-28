import LateDirectTermValid
import LateDirectAtomRead
import LateDirectTermCases
import LateDirectAtomProof0
import LateDirectAtomProof1
import LateDirectAtomProof2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Ending _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem terminal_valid : TermValid Bank.detailTable Bank.poolTable := by
  intro f h
  interval_cases f
  · exact ⟨_, AffineRows.correct (D := Bank.Atoms.concrete) (c := 0) (by decide) AffineRows.agrees0, passed0⟩
  · exact ⟨_, AffineRows.correct (D := Bank.Atoms.concrete) (c := 1) (by decide) AffineRows.agrees1, passed1⟩
  · exact ⟨_, AffineRows.correct (D := Bank.Atoms.concrete) (c := 2) (by decide) AffineRows.agrees2, passed2⟩
  · exact ⟨_,last_correct,passed3⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
