import Uniform2754ChainRimBinsU16B7N2Slot11Data
import Uniform2754ChainRimSliceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
namespace Slot11
set_option Elab.async false
theorem rank720 : slice f 720 20 = true := by decide +kernel
theorem rank740 : slice f 740 20 = true := by decide +kernel
theorem rank760 : slice f 760 20 = true := by decide +kernel
theorem rank780 : slice f 780 20 = true := by decide +kernel
theorem rank800 : slice f 800 20 = true := by decide +kernel
theorem rank820 : slice f 820 20 = true := by decide +kernel
theorem rank840 : slice f 840 20 = true := by decide +kernel
theorem rank860 : slice f 860 20 = true := by decide +kernel
theorem rank880 : slice f 880 20 = true := by decide +kernel
theorem rank900 : slice f 900 20 = true := by decide +kernel
theorem rank920 : slice f 920 20 = true := by decide +kernel
theorem rank940 : slice f 940 20 = true := by decide +kernel

theorem slice720 : slice f 720 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank720) (sliceValid rank740)) (sliceValid rank760)) (sliceValid rank780))

theorem slice800 : slice f 800 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank800) (sliceValid rank820)) (sliceValid rank840)) (sliceValid rank860))

theorem slice880 : slice f 880 80 = true := by
  apply Valid.slice_eq_true
  exact (Valid.next (Valid.next (Valid.next (sliceValid rank880) (sliceValid rank900)) (sliceValid rank920)) (sliceValid rank940))
end Slot11
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
