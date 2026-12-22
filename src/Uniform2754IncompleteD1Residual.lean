import Uniform2754IncompletePathCertified
import Uniform2754IncompletePrefixVacancy

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
open Wave.Cyclic.Discount
open _root_.Uniform2754.IncompletePhaseLossData

/-- Check the sweep comparison for arbitrary widths, including widths that
are not powers of two. -/
theorem areaHeights (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28) :
    Heights q (_root_.Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount.current q) := by
  obtain ⟨d,rows,cert⟩ := testedAll q lo hi
  interval_cases q
  · exact heightsOfTable cert T4 lev_4 (by decide +kernel)
  · exact heightsOfTable cert T5 lev_5 (by decide +kernel)
  · exact heightsOfTable cert T6 lev_6 (by decide +kernel)
  · exact heightsOfTable cert T7 lev_7 (by decide +kernel)
  · exact heightsOfTable cert T8 lev_8 (by decide +kernel)
  · exact heightsOfTable cert T9 lev_9 (by decide +kernel)
  · exact heightsOfTable cert T10 lev_10 (by decide +kernel)
  · exact heightsOfTable cert T11 lev_11 (by decide +kernel)
  · exact heightsOfTable cert T12 lev_12 (by decide +kernel)
  · exact heightsOfTable cert T13 lev_13 (by decide +kernel)
  · exact heightsOfTable cert T14 lev_14 (by decide +kernel)
  · exact heightsOfTable cert T15 lev_15 (by decide +kernel)
  · exact heightsOfTable cert T16 lev_16 (by decide +kernel)
  · exact heightsOfTable cert T17 lev_17 (by decide +kernel)
  · exact heightsOfTable cert T18 lev_18 (by decide +kernel)
  · exact heightsOfTable cert T19 lev_19 (by decide +kernel)
  · exact heightsOfTable cert T20 lev_20 (by decide +kernel)
  · exact heightsOfTable cert T21 lev_21 (by decide +kernel)
  · exact heightsOfTable cert T22 lev_22 (by decide +kernel)
  · exact heightsOfTable cert T23 lev_23 (by decide +kernel)
  · exact heightsOfTable cert T24 lev_24 (by decide +kernel)
  · exact heightsOfTable cert T25 lev_25 (by decide +kernel)
  · exact heightsOfTable cert T26 lev_26 (by decide +kernel)
  · exact heightsOfTable cert T27 lev_27 (by decide +kernel)
  · exact heightsOfTable cert T28 lev_28 (by decide +kernel)

theorem areaResidual {q t h w : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (pos : 1 ≤ t+h) (time : t+h < 46) : ResidualCheck q t h w := by
  obtain ⟨d,rows,cert⟩ := testedAll q lo hi
  refine ⟨_root_.Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount.current q,
    d,cert.book,?_⟩
  have a := (spanBounds (areaHeights q lo hi) (45-(t+h)) (by omega) w).2
  rw [show 45-(t+h)+1 = 46-(t+h) by omega, show 45-(45-(t+h)) = t+h by omega] at a
  exact a

#print axioms areaResidual
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
