import Uniform2754ChainRimBinsU16B7N2Slot10Data
import Uniform2754ChainRimSliceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
theorem rank0 : slice f 0 20 = true := by decide +kernel
theorem rank20 : slice f 20 20 = true := by decide +kernel
theorem rank40 : slice f 40 20 = true := by decide +kernel
theorem rank60 : slice f 60 20 = true := by decide +kernel
theorem rank80 : slice f 80 20 = true := by decide +kernel
theorem rank100 : slice f 100 20 = true := by decide +kernel
theorem rank120 : slice f 120 20 = true := by decide +kernel
theorem rank140 : slice f 140 20 = true := by decide +kernel
theorem rank160 : slice f 160 20 = true := by decide +kernel
theorem rank180 : slice f 180 20 = true := by decide +kernel
theorem rank200 : slice f 200 20 = true := by decide +kernel
theorem rank220 : slice f 220 20 = true := by decide +kernel

theorem slice0 : slice f 0 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank0) (sliceValid rank20)) (sliceValid rank40)) (sliceValid rank60))

theorem slice80 : slice f 80 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank80) (sliceValid rank100)) (sliceValid rank120)) (sliceValid rank140))

theorem slice160 : slice f 160 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank160) (sliceValid rank180)) (sliceValid rank200)) (sliceValid rank220))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
