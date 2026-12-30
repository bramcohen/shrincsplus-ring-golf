import Uniform2754ChainRimBook
import ShrinkHist2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B0N0
namespace Slot0
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 16 0 0 0 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 0 i.val
def f := fastRank 16 0 0 mask bins rows 1
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 1 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨1,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 0 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 1 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 1 i.val
def f := fastRank 16 0 0 mask bins rows 8
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 8 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨8,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 1 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 2 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 2 i.val
def f := fastRank 16 0 0 mask bins rows 8
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 8 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨8,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 2 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 3 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 3 i.val
def f := fastRank 16 0 0 mask bins rows 23
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 23 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨23,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 3 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 4 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 4 i.val
def f := fastRank 16 0 0 mask bins rows 8
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 8 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨8,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 4 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 5 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 5 i.val
def f := fastRank 16 0 0 mask bins rows 36
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 36 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨36,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 5 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 6 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 6 i.val
def f := fastRank 16 0 0 mask bins rows 27
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 27 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨27,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 6 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 7 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 7 i.val
def f := fastRank 16 0 0 mask bins rows 20
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 20 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨20,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 7 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot7
namespace Slot8
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 16 0 0 8 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 8 i.val
def f := fastRank 16 0 0 mask bins rows 8
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 8 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨8,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 8 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 9 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 9 i.val
def f := fastRank 16 0 0 mask bins rows 36
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 36 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨36,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 9 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 10 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 10 i.val
def f := fastRank 16 0 0 mask bins rows 36
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 36 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨36,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 10 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 11 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 11 i.val
def f := fastRank 16 0 0 mask bins rows 49
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 49 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨49,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 11 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 12 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 12 i.val
def f := fastRank 16 0 0 mask bins rows 27
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 27 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨27,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 12 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 13 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 13 i.val
def f := fastRank 16 0 0 mask bins rows 34
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 34 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨34,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 13 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 14 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 14 i.val
def f := fastRank 16 0 0 mask bins rows 21
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 21 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨21,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 14 := ⟨catalog,counts⟩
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
def xyz := eval% buildHistogram 16 0 0 15 255
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 15 i.val
def f := fastRank 16 0 0 mask bins rows 1
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 15 = true := by decide +kernel
theorem catalog : checkRows 16 0 0 mask bins rows 1 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240))
theorem counts : spectrum bins 255 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨1,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 0 0 15 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot15
def catalogue : Catalogue := fun i => match i.val with
 | 0 => Slot0.bucket
 | 1 => Slot1.bucket
 | 2 => Slot2.bucket
 | 3 => Slot3.bucket
 | 4 => Slot4.bucket
 | 5 => Slot5.bucket
 | 6 => Slot6.bucket
 | 7 => Slot7.bucket
 | 8 => Slot8.bucket
 | 9 => Slot9.bucket
 | 10 => Slot10.bucket
 | 11 => Slot11.bucket
 | 12 => Slot12.bucket
 | 13 => Slot13.bucket
 | 14 => Slot14.bucket
 | _ => Slot15.bucket
theorem checked : Listed catalogue 16 0 0 := by
  intro i
  fin_cases i
  · exact Slot0.ready
  · exact Slot1.ready
  · exact Slot2.ready
  · exact Slot3.ready
  · exact Slot4.ready
  · exact Slot5.ready
  · exact Slot6.ready
  · exact Slot7.ready
  · exact Slot8.ready
  · exact Slot9.ready
  · exact Slot10.ready
  · exact Slot11.ready
  · exact Slot12.ready
  · exact Slot13.ready
  · exact Slot14.ready
  · exact Slot15.ready
#print axioms checked
end HistU16B0N0
