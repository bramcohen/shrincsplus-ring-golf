import Uniform2754ChainRimFastSlice
import Uniform2754ChainRimBinsU16B7N2Slot10Data
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
private theorem fs480 : fastSlice 16 7 2 mask bins rows 71 480 160 = true := by decide +kernel
private theorem fs640 : fastSlice 16 7 2 mask bins rows 71 640 160 = true := by decide +kernel
private theorem fs800 : fastSlice 16 7 2 mask bins rows 71 800 160 = true := by decide +kernel
theorem valid480_960 : Valid f 480 960 := (Valid.next (Valid.next (fastSliceValid fs480) (fastSliceValid fs640)) (fastSliceValid fs800))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
