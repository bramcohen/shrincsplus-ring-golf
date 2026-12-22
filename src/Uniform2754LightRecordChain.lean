import Uniform2754LightRecordPrice
import Uniform2754LightChainChecks

/-! UNTESTED. The finite checks of `chain_of_checks` feed `recordPrice_bound`: the first transition lifted over the
chain gives the record price bound for every window of the domain, so the record row inequality needs only the
terminal window Boolean, the menu and slice checks, and the per-stage slice data.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths Paired.Duty.Numeric
open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical
noncomputable section

theorem recordPrice_of_checks {q : ℕ} {i : Fin 3} {p : ℕ → Menu} (data : ℕ → ℕ) (b : ℕ)
    (hu : Event.width i ≤ 64) (hq : q ≤ 28)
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
    (m : ℕ) (hm : m ≤ 6) (w : Window) (hw : domain q w) :
    (3999 * 999^m * H q) * slicedPass 5 (Event.width i) b q w false false
      (Reuse.Later.walk 5 (Event.width i) q (Reuse.Later.fourFast gridUnit i q) m) ≤
    (4000 * 1000^m * rollUnit (Event.width i) q (rowUnit gridUnit q) m) *
      recordPrice (Event.width i) b q (p m) w :=
  recordPrice_bound i q b m (p m) hu hq
    (fun h v hv => chain_of_checks data win menu slices stages m hm h v hv) w hw

#print axioms recordPrice_of_checks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
