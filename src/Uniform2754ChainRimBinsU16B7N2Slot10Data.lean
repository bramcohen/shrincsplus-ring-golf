import Uniform2754ChainRimBook
import ShrinkHist2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N2
namespace Slot10
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 16 7 2 10 1445
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 10 i.val
def f := fastRank 16 7 2 mask bins rows 71
theorem counts : spectrum bins 1445 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨71,bins,rows,xyz.2.2⟩
end Slot10
end HistU16B7N2
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
