import Uniform2754ChainRimBinsU16B7N2Slot10Data
import Uniform2754ChainRimSliceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
theorem rank960 : slice f 960 20 = true := by decide +kernel
theorem rank980 : slice f 980 20 = true := by decide +kernel
theorem rank1000 : slice f 1000 20 = true := by decide +kernel
theorem rank1020 : slice f 1020 20 = true := by decide +kernel
theorem rank1040 : slice f 1040 20 = true := by decide +kernel
theorem rank1060 : slice f 1060 20 = true := by decide +kernel
theorem rank1080 : slice f 1080 20 = true := by decide +kernel
theorem rank1100 : slice f 1100 20 = true := by decide +kernel
theorem rank1120 : slice f 1120 20 = true := by decide +kernel
theorem rank1140 : slice f 1140 20 = true := by decide +kernel
theorem rank1160 : slice f 1160 20 = true := by decide +kernel
theorem rank1180 : slice f 1180 20 = true := by decide +kernel

theorem slice960 : slice f 960 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank960) (sliceValid rank980)) (sliceValid rank1000)) (sliceValid rank1020))

theorem slice1040 : slice f 1040 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank1040) (sliceValid rank1060)) (sliceValid rank1080)) (sliceValid rank1100))

theorem slice1120 : slice f 1120 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank1120) (sliceValid rank1140)) (sliceValid rank1160)) (sliceValid rank1180))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
