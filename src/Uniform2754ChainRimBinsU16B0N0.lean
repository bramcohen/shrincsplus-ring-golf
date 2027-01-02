import Uniform2754ChainRimBook
import ShrinkHist2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B0N0
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
namespace Slot0
private def x := eval% buildHistogram 16 0 0 0 255
def bucket : Bucket := ⟨1,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 0 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot0
namespace Slot1
private def x := eval% buildHistogram 16 0 0 1 255
def bucket : Bucket := ⟨8,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 1 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot1
namespace Slot2
private def x := eval% buildHistogram 16 0 0 2 255
def bucket : Bucket := ⟨8,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 2 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot2
namespace Slot3
private def x := eval% buildHistogram 16 0 0 3 255
def bucket : Bucket := ⟨23,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 3 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot3
namespace Slot4
private def x := eval% buildHistogram 16 0 0 4 255
def bucket : Bucket := ⟨8,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 4 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot4
namespace Slot5
private def x := eval% buildHistogram 16 0 0 5 255
def bucket : Bucket := ⟨36,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 5 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot5
namespace Slot6
private def x := eval% buildHistogram 16 0 0 6 255
def bucket : Bucket := ⟨27,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 6 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot6
namespace Slot7
private def x := eval% buildHistogram 16 0 0 7 255
def bucket : Bucket := ⟨20,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 7 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot7
namespace Slot8
private def x := eval% buildHistogram 16 0 0 8 255
def bucket : Bucket := ⟨8,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 8 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot8
namespace Slot9
private def x := eval% buildHistogram 16 0 0 9 255
def bucket : Bucket := ⟨36,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 9 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot9
namespace Slot10
private def x := eval% buildHistogram 16 0 0 10 255
def bucket : Bucket := ⟨36,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 10 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot10
namespace Slot11
private def x := eval% buildHistogram 16 0 0 11 255
def bucket : Bucket := ⟨49,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 11 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot11
namespace Slot12
private def x := eval% buildHistogram 16 0 0 12 255
def bucket : Bucket := ⟨27,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 12 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot12
namespace Slot13
private def x := eval% buildHistogram 16 0 0 13 255
def bucket : Bucket := ⟨34,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 13 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot13
namespace Slot14
private def x := eval% buildHistogram 16 0 0 14 255
def bucket : Bucket := ⟨21,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 14 := by apply Bucket.good_of_4 <;> decide +kernel
end Slot14
namespace Slot15
private def x := eval% buildHistogram 16 0 0 15 255
def bucket : Bucket := ⟨1,x.1,x.2.1,x.2.2⟩
theorem ready : bucket.Good 16 0 0 15 := by apply Bucket.good_of_4 <;> decide +kernel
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
end HistU16B0N0
