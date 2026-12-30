import Uniform2754ChainRimHistU64B1N2At8
import Uniform2754ChainRimBook
import ShrinkHist2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace TrialU64B1N2
namespace Slot8
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 8 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 8 i.val
def f := fastRank 64 1 2 mask bins rows 7
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 7 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨7,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 8 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot8
namespace Slot9
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 9 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 9 i.val
def f := fastRank 64 1 2 mask bins rows 43
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 43 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨43,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 9 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot9
namespace Slot10
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 10 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 10 i.val
def f := fastRank 64 1 2 mask bins rows 43
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 43 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨43,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 10 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot10
namespace Slot11
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 11 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 11 i.val
def f := fastRank 64 1 2 mask bins rows 150
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 150 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨150,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 11 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot11
namespace Slot12
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 12 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 12 i.val
def f := fastRank 64 1 2 mask bins rows 43
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 43 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨43,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 12 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot12
namespace Slot13
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 13 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 13 i.val
def f := fastRank 64 1 2 mask bins rows 180
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 180 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨180,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 13 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot13
namespace Slot14
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 14 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 14 i.val
def f := fastRank 64 1 2 mask bins rows 180
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 180 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨180,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 14 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot14
namespace Slot15
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 15 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 15 i.val
def f := fastRank 64 1 2 mask bins rows 180
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 180 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨180,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 15 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot15
theorem eq8 : Slot8.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot8.bucket := rfl
#print axioms eq8
theorem eq9 : Slot9.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot9.bucket := rfl
#print axioms eq9
theorem eq10 : Slot10.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot10.bucket := rfl
#print axioms eq10
theorem eq11 : Slot11.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot11.bucket := rfl
#print axioms eq11
theorem eq12 : Slot12.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot12.bucket := rfl
#print axioms eq12
theorem eq13 : Slot13.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot13.bucket := rfl
#print axioms eq13
theorem eq14 : Slot14.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot14.bucket := rfl
#print axioms eq14
theorem eq15 : Slot15.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU64B1N2.Slot15.bucket := rfl
#print axioms eq15
