import Uniform2754ChainRimFastSlice
import Uniform2754ChainRimBinsU16B7N2Slot11Data
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot11
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
private theorem fs0 : fastSlice 16 7 2 mask bins rows 375 0 160 = true := by decide +kernel
private theorem fs160 : fastSlice 16 7 2 mask bins rows 375 160 160 = true := by decide +kernel
private theorem fs320 : fastSlice 16 7 2 mask bins rows 375 320 160 = true := by decide +kernel
theorem valid0_480 : Valid f 0 480 := (Valid.next (Valid.next (fastSliceValid fs0) (fastSliceValid fs160)) (fastSliceValid fs320))
end Slot11
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
