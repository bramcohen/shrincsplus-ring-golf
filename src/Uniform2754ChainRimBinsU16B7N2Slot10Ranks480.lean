import Uniform2754ChainRimBinsU16B7N2Slot10Data
import Uniform2754ChainRimSliceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
theorem rank480 : slice f 480 20 = true := by decide +kernel
theorem rank500 : slice f 500 20 = true := by decide +kernel
theorem rank520 : slice f 520 20 = true := by decide +kernel
theorem rank540 : slice f 540 20 = true := by decide +kernel
theorem rank560 : slice f 560 20 = true := by decide +kernel
theorem rank580 : slice f 580 20 = true := by decide +kernel
theorem rank600 : slice f 600 20 = true := by decide +kernel
theorem rank620 : slice f 620 20 = true := by decide +kernel
theorem rank640 : slice f 640 20 = true := by decide +kernel
theorem rank660 : slice f 660 20 = true := by decide +kernel
theorem rank680 : slice f 680 20 = true := by decide +kernel
theorem rank700 : slice f 700 20 = true := by decide +kernel

theorem slice480 : slice f 480 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank480) (sliceValid rank500)) (sliceValid rank520)) (sliceValid rank540))

theorem slice560 : slice f 560 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank560) (sliceValid rank580)) (sliceValid rank600)) (sliceValid rank620))

theorem slice640 : slice f 640 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank640) (sliceValid rank660)) (sliceValid rank680)) (sliceValid rank700))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
