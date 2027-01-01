import Uniform2754ChainRimBook
import ShrinkHist2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU64B1N2
namespace Slot0
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 0 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 0 i.val
def f := fastRank 64 1 2 mask bins rows 1
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 1 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨1,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 0 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot0
namespace Slot1
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 1 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 1 i.val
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
theorem ready : bucket.Good 64 1 2 1 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot1
namespace Slot2
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 2 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 2 i.val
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
theorem ready : bucket.Good 64 1 2 2 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot2
namespace Slot3
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 3 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 3 i.val
def f := fastRank 64 1 2 mask bins rows 37
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 37 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨37,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 3 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot3
namespace Slot4
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 4 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 4 i.val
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
theorem ready : bucket.Good 64 1 2 4 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot4
namespace Slot5
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 5 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 5 i.val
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
theorem ready : bucket.Good 64 1 2 5 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot5
namespace Slot6
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 6 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 6 i.val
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
theorem ready : bucket.Good 64 1 2 6 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot6
namespace Slot7
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 64 1 2 7 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 7 i.val
def f := fastRank 64 1 2 mask bins rows 114
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 64 1 2 mask bins rows 114 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨114,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 64 1 2 7 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot7
