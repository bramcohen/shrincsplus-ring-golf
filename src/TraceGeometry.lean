import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem pairRead (v : Path) {r d : ℕ} (hr : r<14) (hd : d<width 16 r) (h : ¬(r=13 ∧ d=2)) :
  pos 16 (tag v 0) r (d+1) = child (edge v (offset r+d)) ∧
  Rank.endpoint 16 v r d = sibling (edge v (offset r+d)) := by
 have w : ¬(r=13 ∧ d+1=width 16 r) := by
  rintro ⟨rfl,e⟩
  change d+1=3 at e
  omega
 change step 16 r d (pos 16 (tag v 0) r d) (Whole2049.bit (tag v 0) (code 16 r) d) = _ ∧ _
 unfold Rank.endpoint RootPrice.sib
 rw [actual _ _ _ hr hd,wireBit _ hr hd]
 simp only [step,if_neg w,child,sibling,edge,and_self]
end
end Short2755.Primary.Trio.Track
