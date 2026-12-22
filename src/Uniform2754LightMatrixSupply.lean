import Uniform2754LightMatrixReuse
import Uniform2754LightKernelReuse
import Uniform2754LightFoldTiles

/-! UNTESTED. Store two continuation tiles and one terminal scalar. All fitted menus with the same occupancy columns can use the same data. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

structure MatrixSupply where
  lanes : Bool → LaneTable
  last : ℕ → ℕ → ℕ → ℕ

namespace MatrixSupply

def markedTable (S : MatrixSupply) := reusedTicket (S.lanes false) S.last

structure Valid (S : MatrixSupply) (u b q : ℕ) (p : Menu) : Prop where
  seen : ∀ i, KernelValid u b q p i true (S.lanes i)
  start : KernelValid u b q p false false S.markedTable

theorem of_fold {u b q : ℕ} {M : Bank} {p : Menu} (S : MatrixSupply)
    (matrix : MatrixValid u b q M)
    (folds : ∀ i, ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
      foldCheck (_root_.Uniform2754.LightMatrixBank.continuation M i) p k n e (S.lanes i k n e) = true)
    (tails : ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
      S.last k n e = ticketTail M p k n e (min (k+n) 2)) :
    S.Valid u b q p := by
  have tiles : ContinuationTiles M q p S.lanes := ContinuationTiles_of_fold folds
  exact ⟨matrix.kernels tiles, matrix.reused tiles S.last tails⟩

theorem Valid.transfer {S : MatrixSupply} {u b q r : ℕ} {p p' : Menu}
    (ok : S.Valid u b q p) (size : r ≤ q)
    (same : ∀ g < 6, p' g 0 = p g 0 ∧ p' g 1 = p g 1) :
    S.Valid u b r p' :=
  ⟨fun i => (ok.seen i).transfer size same, ok.start.transfer size same⟩

#print axioms of_fold
#print axioms Valid.transfer
end MatrixSupply
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
