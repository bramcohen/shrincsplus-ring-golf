import Uniform2754IncompletePathBooks
import Uniform2754IncompletePathWindowBridge
import Uniform2754IncompletePathFeeProof
import Uniform2754IncompletePathPaid
import Uniform2754IncompletePathData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
open Contacts.Wave.Cyclic.Discount
open _root_.Uniform2754.IncompletePhaseLossData
open _root_.Uniform2754.IncompletePathData
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem windowsChecked (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28) : WindowChecks q := by
  obtain ⟨d,rows,cert⟩ := testedAll q lo hi
  interval_cases q
  · exact windowOfTable cert T4 lev_4 (by decide +kernel)
  · exact windowOfTable cert T5 lev_5 (by decide +kernel)
  · exact windowOfTable cert T6 lev_6 (by decide +kernel)
  · exact windowOfTable cert T7 lev_7 (by decide +kernel)
  · exact windowOfTable cert T8 lev_8 (by decide +kernel)
  · exact windowOfTable cert T9 lev_9 (by decide +kernel)
  · exact windowOfTable cert T10 lev_10 (by decide +kernel)
  · exact windowOfTable cert T11 lev_11 (by decide +kernel)
  · exact windowOfTable cert T12 lev_12 (by decide +kernel)
  · exact windowOfTable cert T13 lev_13 (by decide +kernel)
  · exact windowOfTable cert T14 lev_14 (by decide +kernel)
  · exact windowOfTable cert T15 lev_15 (by decide +kernel)
  · exact windowOfTable cert T16 lev_16 (by decide +kernel)
  · exact windowOfTable cert T17 lev_17 (by decide +kernel)
  · exact windowOfTable cert T18 lev_18 (by decide +kernel)
  · exact windowOfTable cert T19 lev_19 (by decide +kernel)
  · exact windowOfTable cert T20 lev_20 (by decide +kernel)
  · exact windowOfTable cert T21 lev_21 (by decide +kernel)
  · exact windowOfTable cert T22 lev_22 (by decide +kernel)
  · exact windowOfTable cert T23 lev_23 (by decide +kernel)
  · exact windowOfTable cert T24 lev_24 (by decide +kernel)
  · exact windowOfTable cert T25 lev_25 (by decide +kernel)
  · exact windowOfTable cert T26 lev_26 (by decide +kernel)
  · exact windowOfTable cert T27 lev_27 (by decide +kernel)
  · exact windowOfTable cert T28 lev_28 (by decide +kernel)

theorem pathChecked (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28) : Checks q := by
  refine ⟨tRet_val,sendChecksOfPrices ?_,windowsChecked q lo hi⟩
  rw [show feeList = SD by decide +kernel]
  exact send_val

#print axioms pathChecked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
