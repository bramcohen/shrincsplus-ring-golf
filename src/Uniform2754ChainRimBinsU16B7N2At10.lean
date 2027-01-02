import Uniform2754ChainRimBook
import ShrinkHist2752
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks0
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks240
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks480
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks720
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks960
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks1200
import Uniform2754ChainRimBinsU16B7N2Slot10Ranks1440
import Uniform2754ChainRimBinsU16B7N2Slot10Spectrum
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks0
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks240
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks480
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks720
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks960
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks1200
import Uniform2754ChainRimBinsU16B7N2Slot11Ranks1440
import Uniform2754ChainRimBinsU16B7N2Slot11Spectrum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
namespace Slot10
theorem slice1440 : slice f 1440 5 = true := rank1440
theorem catalog : checkRows 16 7 2 mask bins rows 71 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240)) (sliceValid slice320)) (sliceValid slice400)) (sliceValid slice480)) (sliceValid slice560)) (sliceValid slice640)) (sliceValid slice720)) (sliceValid slice800)) (sliceValid slice880)) (sliceValid slice960)) (sliceValid slice1040)) (sliceValid slice1120)) (sliceValid slice1200)) (sliceValid slice1280)) (sliceValid slice1360)) (sliceValid slice1440))
def bucket : Bucket := ⟨71,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 7 2 10 := ⟨catalog,counts⟩
end Slot10

namespace Slot11
theorem slice1440 : slice f 1440 5 = true := rank1440
theorem catalog : checkRows 16 7 2 mask bins rows 375 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240)) (sliceValid slice320)) (sliceValid slice400)) (sliceValid slice480)) (sliceValid slice560)) (sliceValid slice640)) (sliceValid slice720)) (sliceValid slice800)) (sliceValid slice880)) (sliceValid slice960)) (sliceValid slice1040)) (sliceValid slice1120)) (sliceValid slice1200)) (sliceValid slice1280)) (sliceValid slice1360)) (sliceValid slice1440))
def bucket : Bucket := ⟨375,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 7 2 11 := ⟨catalog,counts⟩
end Slot11
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
