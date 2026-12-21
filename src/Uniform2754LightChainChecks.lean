import Uniform2754LightChainTerminal
import Uniform2754LightStageSlices
import Uniform2754LightStoredPrice
import Uniform2754LightDotWindows

/-! UNTESTED. The T2 chain from finite checks only.  `chain_of_checks` takes the window Boolean of the terminal source
(`windowsAll` on the dot loop), the stored-price menu and slice checks of `TerminalPrice`, and for each stage `m < 6`
the three slice families of `stage_of_slices` (matrix rows, profile batches, windows).  Its conclusion is the chain
inequality of `chain_of_terminal` for the stored load `L7 q data`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section

theorem chain_of_checks {q : ℕ} {i : Fin 3} {p : ℕ → Menu} (data : ℕ → ℕ)
    (win : windowsAll q (fun w => decide (∀ (i : Fin 3) (h : Bool),
      2^144 * dotLoop i q h false w ≤ (L7 q data h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0)) = true)
    (menu : terminalMenuCheck (p 0) data = true)
    (slices : ∀ k ≤ q, terminalSlice q data k = true)
    (stages : ∀ m < 6, ∃ (digit : ℕ → ℕ → ℕ) (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ),
      4096 ∣ den (Event.width i) (7-(m+1)) ∧
      (∀ k ≤ q, matrixSlice (Event.width i) (7-(m+1)) q (p m) digit k = true) ∧
      (∀ k ≤ q, profileBatch (Event.width i) (7-(m+1)) q (fun w => coeff (profileRep w)) k = true) ∧
      (∀ k ≤ q, windowSlice q k (stageWindowCheck (Event.width i) (7-(m+1)) q (p (m+1)) (p m)
        digit coeff cut) = true))
    (m : ℕ) (hm : m ≤ 6) (h : Bool) (w : Window) (hw : domain q w) :
    (3999 * 999^m * H q) *
        slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) m h true w ≤
      (4000 * 1000^m * rollUnit (Event.width i) q (rowUnit gridUnit q) m) *
        P q (p m) h true w := by
  refine chain_of_terminal (terminalSource_of_windows q (L7 q data) win)
    (terminal_of_slices q (p 0) data menu slices) ?_ m hm h w hw
  intro m hm
  obtain ⟨digit, coeff, cut, hd, matrix, profiles, windows⟩ := stages m hm
  exact stage_of_slices _ _ q (p (m+1)) (p m) digit coeff cut hd matrix profiles windows

#print axioms chain_of_checks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
