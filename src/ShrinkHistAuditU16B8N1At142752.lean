import Uniform2754ChainRimHistU16B8N1At14
import Uniform2754ChainRimBook
import ShrinkHist2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts
namespace TrialU16B8N1
namespace Slot14
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 16 8 1 14 2025
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 14 i.val
def f := fastRank 16 8 1 mask bins rows 315
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 80 = true := by decide +kernel
theorem slice320 : slice f 320 80 = true := by decide +kernel
theorem slice400 : slice f 400 80 = true := by decide +kernel
theorem slice480 : slice f 480 80 = true := by decide +kernel
theorem slice560 : slice f 560 80 = true := by decide +kernel
theorem slice640 : slice f 640 80 = true := by decide +kernel
theorem slice720 : slice f 720 80 = true := by decide +kernel
theorem slice800 : slice f 800 80 = true := by decide +kernel
theorem slice880 : slice f 880 80 = true := by decide +kernel
theorem slice960 : slice f 960 80 = true := by decide +kernel
theorem slice1040 : slice f 1040 80 = true := by decide +kernel
theorem slice1120 : slice f 1120 80 = true := by decide +kernel
theorem slice1200 : slice f 1200 80 = true := by decide +kernel
theorem slice1280 : slice f 1280 80 = true := by decide +kernel
theorem slice1360 : slice f 1360 80 = true := by decide +kernel
theorem slice1440 : slice f 1440 80 = true := by decide +kernel
theorem slice1520 : slice f 1520 80 = true := by decide +kernel
theorem slice1600 : slice f 1600 80 = true := by decide +kernel
theorem slice1680 : slice f 1680 80 = true := by decide +kernel
theorem slice1760 : slice f 1760 80 = true := by decide +kernel
theorem slice1840 : slice f 1840 80 = true := by decide +kernel
theorem slice1920 : slice f 1920 80 = true := by decide +kernel
theorem slice2000 : slice f 2000 25 = true := by decide +kernel
theorem catalog : checkRows 16 8 1 mask bins rows 315 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240)) (sliceValid slice320)) (sliceValid slice400)) (sliceValid slice480)) (sliceValid slice560)) (sliceValid slice640)) (sliceValid slice720)) (sliceValid slice800)) (sliceValid slice880)) (sliceValid slice960)) (sliceValid slice1040)) (sliceValid slice1120)) (sliceValid slice1200)) (sliceValid slice1280)) (sliceValid slice1360)) (sliceValid slice1440)) (sliceValid slice1520)) (sliceValid slice1600)) (sliceValid slice1680)) (sliceValid slice1760)) (sliceValid slice1840)) (sliceValid slice1920)) (sliceValid slice2000))
theorem counts : spectrum bins 2025 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨315,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 8 1 14 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms slice320
#print axioms slice400
#print axioms slice480
#print axioms slice560
#print axioms slice640
#print axioms slice720
#print axioms slice800
#print axioms slice880
#print axioms slice960
#print axioms slice1040
#print axioms slice1120
#print axioms slice1200
#print axioms slice1280
#print axioms slice1360
#print axioms slice1440
#print axioms slice1520
#print axioms slice1600
#print axioms slice1680
#print axioms slice1760
#print axioms slice1840
#print axioms slice1920
#print axioms slice2000
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot14
namespace Slot15
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
def xyz := eval% buildHistogram 16 8 1 15 2025
def bins := xyz.1
def rows := xyz.2.1
def mask : Masks.Mask := fun i => Nat.testBit 15 i.val
def f := fastRank 16 8 1 mask bins rows 303
theorem slice0 : slice f 0 80 = true := by decide +kernel
theorem slice80 : slice f 80 80 = true := by decide +kernel
theorem slice160 : slice f 160 80 = true := by decide +kernel
theorem slice240 : slice f 240 80 = true := by decide +kernel
theorem slice320 : slice f 320 80 = true := by decide +kernel
theorem slice400 : slice f 400 80 = true := by decide +kernel
theorem slice480 : slice f 480 80 = true := by decide +kernel
theorem slice560 : slice f 560 80 = true := by decide +kernel
theorem slice640 : slice f 640 80 = true := by decide +kernel
theorem slice720 : slice f 720 80 = true := by decide +kernel
theorem slice800 : slice f 800 80 = true := by decide +kernel
theorem slice880 : slice f 880 80 = true := by decide +kernel
theorem slice960 : slice f 960 80 = true := by decide +kernel
theorem slice1040 : slice f 1040 80 = true := by decide +kernel
theorem slice1120 : slice f 1120 80 = true := by decide +kernel
theorem slice1200 : slice f 1200 80 = true := by decide +kernel
theorem slice1280 : slice f 1280 80 = true := by decide +kernel
theorem slice1360 : slice f 1360 80 = true := by decide +kernel
theorem slice1440 : slice f 1440 80 = true := by decide +kernel
theorem slice1520 : slice f 1520 80 = true := by decide +kernel
theorem slice1600 : slice f 1600 80 = true := by decide +kernel
theorem slice1680 : slice f 1680 80 = true := by decide +kernel
theorem slice1760 : slice f 1760 80 = true := by decide +kernel
theorem slice1840 : slice f 1840 80 = true := by decide +kernel
theorem slice1920 : slice f 1920 80 = true := by decide +kernel
theorem slice2000 : slice f 2000 25 = true := by decide +kernel
theorem catalog : checkRows 16 8 1 mask bins rows 303 = true := by
  apply Valid.done
  rw [←fastRankEq]
  exact (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (sliceValid slice0) (sliceValid slice80)) (sliceValid slice160)) (sliceValid slice240)) (sliceValid slice320)) (sliceValid slice400)) (sliceValid slice480)) (sliceValid slice560)) (sliceValid slice640)) (sliceValid slice720)) (sliceValid slice800)) (sliceValid slice880)) (sliceValid slice960)) (sliceValid slice1040)) (sliceValid slice1120)) (sliceValid slice1200)) (sliceValid slice1280)) (sliceValid slice1360)) (sliceValid slice1440)) (sliceValid slice1520)) (sliceValid slice1600)) (sliceValid slice1680)) (sliceValid slice1760)) (sliceValid slice1840)) (sliceValid slice1920)) (sliceValid slice2000))
theorem counts : spectrum bins 2025 = xyz.2.2 := by decide +kernel
def bucket : Bucket := ⟨303,bins,rows,xyz.2.2⟩
theorem ready : bucket.Good 16 8 1 15 := ⟨catalog,counts⟩
#print axioms slice0
#print axioms slice80
#print axioms slice160
#print axioms slice240
#print axioms slice320
#print axioms slice400
#print axioms slice480
#print axioms slice560
#print axioms slice640
#print axioms slice720
#print axioms slice800
#print axioms slice880
#print axioms slice960
#print axioms slice1040
#print axioms slice1120
#print axioms slice1200
#print axioms slice1280
#print axioms slice1360
#print axioms slice1440
#print axioms slice1520
#print axioms slice1600
#print axioms slice1680
#print axioms slice1760
#print axioms slice1840
#print axioms slice1920
#print axioms slice2000
#print axioms catalog
#print axioms counts
#print axioms ready
end Slot15
theorem eq14 : Slot14.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU16B8N1.Slot14.bucket := rfl
#print axioms eq14
theorem eq15 : Slot15.bucket = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU16B8N1.Slot15.bucket := rfl
#print axioms eq15
