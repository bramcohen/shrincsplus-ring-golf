import Uniform2754LightMatrixKernels
import Uniform2754LightRoundedTicket

/-! UNTESTED. The ticket and continuation menus may differ. The matrix depends on neither. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


open _root_.Uniform2754.LightMatrixBank

theorem matrixInvoice (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (M : Bank) (p : Menu) (K : Bool → FitMenu.LaneTable)
    (B : ℕ → ℕ → ℕ → _root_.Uniform2754.LightKernelWords.Block)
    (matrix : FitMenu.MatrixValid (Event.width i) b (t.val+1) M)
    (exactTiles : FitMenu.ContinuationTiles M (t.val+1) p K)
    (upperTiles : ∀ k ≤ t.val+1, ∀ n ≤ t.val+1-k, ∀ e ≤ n,
      (B k n e).accepts (_root_.Uniform2754.LightMatrixBank.ticket M) (A.menus i (6-b)) k n e = true) :
    (∀ T, TicketCheck A t b i T
      (FitMenu.kernelPrice (t.val+1) (A.menus i (6-b)) (roundedTable B))) ∧
    (∀ h, FitMenu.WeightValid (Event.width i) b (t.val+1) p h true
      (FitMenu.kernelPrice (t.val+1) p (K h))) ∧
    (∀ h, FitMenu.WeightRoot (Event.width i) b (t.val+1) p h true
      (FitMenu.kernelPrice (t.val+1) p (K h))) :=
  ⟨fun T => TicketCheck.of_blocks A t b i T (_root_.Uniform2754.LightMatrixBank.ticket M) B matrix.ticketWords upperTiles,
    matrix.prices exactTiles⟩

#print axioms matrixInvoice
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
