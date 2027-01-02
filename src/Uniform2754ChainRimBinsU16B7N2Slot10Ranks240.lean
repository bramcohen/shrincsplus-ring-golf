import Uniform2754ChainRimBinsU16B7N2Slot10Data
import Uniform2754ChainRimSliceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
theorem rank240 : slice f 240 20 = true := by decide +kernel
theorem rank260 : slice f 260 20 = true := by decide +kernel
theorem rank280 : slice f 280 20 = true := by decide +kernel
theorem rank300 : slice f 300 20 = true := by decide +kernel
theorem rank320 : slice f 320 20 = true := by decide +kernel
theorem rank340 : slice f 340 20 = true := by decide +kernel
theorem rank360 : slice f 360 20 = true := by decide +kernel
theorem rank380 : slice f 380 20 = true := by decide +kernel
theorem rank400 : slice f 400 20 = true := by decide +kernel
theorem rank420 : slice f 420 20 = true := by decide +kernel
theorem rank440 : slice f 440 20 = true := by decide +kernel
theorem rank460 : slice f 460 20 = true := by decide +kernel

theorem slice240 : slice f 240 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank240) (sliceValid rank260)) (sliceValid rank280)) (sliceValid rank300))

theorem slice320 : slice f 320 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank320) (sliceValid rank340)) (sliceValid rank360)) (sliceValid rank380))

theorem slice400 : slice f 400 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank400) (sliceValid rank420)) (sliceValid rank440)) (sliceValid rank460))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
