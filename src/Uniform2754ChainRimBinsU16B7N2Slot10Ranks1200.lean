import Uniform2754ChainRimBinsU16B7N2Slot10Data
import Uniform2754ChainRimSliceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
theorem rank1200 : slice f 1200 20 = true := by decide +kernel
theorem rank1220 : slice f 1220 20 = true := by decide +kernel
theorem rank1240 : slice f 1240 20 = true := by decide +kernel
theorem rank1260 : slice f 1260 20 = true := by decide +kernel
theorem rank1280 : slice f 1280 20 = true := by decide +kernel
theorem rank1300 : slice f 1300 20 = true := by decide +kernel
theorem rank1320 : slice f 1320 20 = true := by decide +kernel
theorem rank1340 : slice f 1340 20 = true := by decide +kernel
theorem rank1360 : slice f 1360 20 = true := by decide +kernel
theorem rank1380 : slice f 1380 20 = true := by decide +kernel
theorem rank1400 : slice f 1400 20 = true := by decide +kernel
theorem rank1420 : slice f 1420 20 = true := by decide +kernel

theorem slice1200 : slice f 1200 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank1200) (sliceValid rank1220)) (sliceValid rank1240)) (sliceValid rank1260))

theorem slice1280 : slice f 1280 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank1280) (sliceValid rank1300)) (sliceValid rank1320)) (sliceValid rank1340))

theorem slice1360 : slice f 1360 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank1360) (sliceValid rank1380)) (sliceValid rank1400)) (sliceValid rank1420))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
