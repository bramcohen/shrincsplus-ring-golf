import Uniform2754ChainRimFastSlice
import Uniform2754ChainRimBinsU16B7N2Slot10Data
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
private theorem fs960 : fastSlice 16 7 2 mask bins rows 71 960 160 = true := by decide +kernel
private theorem fs1120 : fastSlice 16 7 2 mask bins rows 71 1120 160 = true := by decide +kernel
private theorem fs1280 : fastSlice 16 7 2 mask bins rows 71 1280 160 = true := by decide +kernel
private theorem fs1440 : fastSlice 16 7 2 mask bins rows 71 1440 5 = true := by decide +kernel
theorem valid960_1445 : Valid f 960 1445 := (Valid.next (Valid.next (Valid.next (fastSliceValid fs960) (fastSliceValid fs1120)) (fastSliceValid fs1280)) (fastSliceValid fs1440))
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
