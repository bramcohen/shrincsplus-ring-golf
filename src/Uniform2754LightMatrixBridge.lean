import Uniform2754LightMatrixRead
import Uniform2754LightKernelBridge

/-! UNTESTED. Use the canonical class once for each split, independently of starting count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open Paired.RapidRank
open _root_.Uniform2754.LightMatrixBank

def MatrixValid (u b q : ℕ) (M : Bank) : Prop :=
  ∀ n ≤ q, ∀ e ≤ n,
    splitCheck M (widthAt (kindAt u b)) (blockAt (kindAt u b)) e (n-e) = true

theorem MatrixValid.ticketWords {u b q : ℕ} {M : Bank} (ok : MatrixValid u b q M) :
    ∀ n ≤ q, ∀ e ≤ n, ∀ h t, _root_.Uniform2754.LightMatrixBank.ticket M e (n-e) h t = rowWords7 u b false false e (n-e) h t :=
  fun n hn e he h t => ticket_eq (ok n hn e he) h t

theorem MatrixValid.continuationWords {u b q : ℕ} {M : Bank} (ok : MatrixValid u b q M)
    (i : Bool) :
    ∀ n ≤ q, ∀ e ≤ n, ∀ h t, _root_.Uniform2754.LightMatrixBank.continuation M i e (n-e) h t = rowWords7 u b i true e (n-e) h t :=
  fun n hn e he h t => continuation_eq (ok n hn e he) i h t

#print axioms MatrixValid.ticketWords
#print axioms MatrixValid.continuationWords
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
