import Uniform2754ChainRimBinsU16B7N0At0
import Uniform2754ChainRimBinsU16B7N0At2
import Uniform2754ChainRimBinsU16B7N0At4
import Uniform2754ChainRimBinsU16B7N0At6
import Uniform2754ChainRimBinsU16B7N0At8
import Uniform2754ChainRimBinsU16B7N0At10
import Uniform2754ChainRimBinsU16B7N0At12
import Uniform2754ChainRimBinsU16B7N0At14
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace HistU16B7N0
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
theorem checked : Listed catalogue 16 7 0 := by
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
end HistU16B7N0
