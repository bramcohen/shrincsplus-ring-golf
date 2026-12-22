import Uniform2754LightRoundedCells
import Uniform2754LightKernelBridge
import Uniform2754LightLaneTicket

/-! UNTESTED. The proof uses the exact table symbolically. The data file stores only the packed upper cells. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

open _root_.Uniform2754.LightKernelWords

def roundedTable (B : ℕ → ℕ → ℕ → _root_.Uniform2754.LightKernelWords.Block) : FitMenu.LaneTable :=
  fun k n e => (B k n e).upper

theorem TicketCheck.of_blocks (A : TicketInputs) (t : Fin 28) (b : ℕ)
    (i : Fin 3) (T : FitMenu.WeightTable) (M : _root_.Uniform2754.LightRows.Words)
    (B : ℕ → ℕ → ℕ → _root_.Uniform2754.LightKernelWords.Block)
    (words : ∀ n ≤ t.val+1, ∀ e ≤ n, ∀ h d, M e (n-e) h d =
      rowWords7 (Event.width i) b false false e (n-e) h d)
    (tiles : ∀ k ≤ t.val+1, ∀ n ≤ t.val+1-k, ∀ e ≤ n,
      (B k n e).accepts M (A.menus i (6-b)) k n e = true) :
    TicketCheck A t b i T
      (FitMenu.kernelPrice (t.val+1) (A.menus i (6-b)) (roundedTable B)) := by
  let p := A.menus i (6-b)
  have valid : FitMenu.KernelValid (Event.width i) b (t.val+1) p false false
      (_root_.Uniform2754.LightKernelWords.cell M p) := by
    apply FitMenu.KernelValid.of_words M words
    intro k _ n _ e _
    simp [_root_.Uniform2754.LightKernelWords.check, List.all_eq_true]
  apply TicketCheck.of_lane_bound
  apply valid.bound
  intro k hk n hn e he g hg d hd
  exact (B k n e).sound M p k n e (tiles k hk n hn e he) g hg d hd

#print axioms TicketCheck.of_blocks
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
