import Uniform2754ChainRimBook
import ShrinkHist2752
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks0
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks240
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks480
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks720
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks960
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks1200
import Uniform2754ChainRimBinsU16B7N2Slot0Ranks1440
import Uniform2754ChainRimBinsU16B7N2Slot0Spectrum
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks0
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks240
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks480
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks720
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks960
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks1200
import Uniform2754ChainRimBinsU16B7N2Slot1Ranks1440
import Uniform2754ChainRimBinsU16B7N2Slot1Spectrum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
namespace Slot0
theorem slice1440 : slice f 1440 5 = true := rank1440
theorem catalog : checkRows 16 7 2 mask bins rows 1 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240)) (sliceValid slice320)) (sliceValid slice400)) (sliceValid slice480)) (sliceValid slice560)) (sliceValid slice640)) (sliceValid slice720)) (sliceValid slice800)) (sliceValid slice880)) (sliceValid slice960)) (sliceValid slice1040)) (sliceValid slice1120)) (sliceValid slice1200)) (sliceValid slice1280)) (sliceValid slice1360)) (sliceValid slice1440))
def bucket : Bucket := ⟨1,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 7 2 0 := ⟨catalog,counts⟩
end Slot0

namespace Slot1
theorem slice1440 : slice f 1440 5 = true := rank1440
theorem catalog : checkRows 16 7 2 mask bins rows 9 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240)) (sliceValid slice320)) (sliceValid slice400)) (sliceValid slice480)) (sliceValid slice560)) (sliceValid slice640)) (sliceValid slice720)) (sliceValid slice800)) (sliceValid slice880)) (sliceValid slice960)) (sliceValid slice1040)) (sliceValid slice1120)) (sliceValid slice1200)) (sliceValid slice1280)) (sliceValid slice1360)) (sliceValid slice1440))
def bucket : Bucket := ⟨9,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 7 2 1 := ⟨catalog,counts⟩
end Slot1
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
