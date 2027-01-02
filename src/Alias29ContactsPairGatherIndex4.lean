import Alias29ContactsPairGatherQuad40
import Alias29ContactsPairGatherQuad41
import Alias29ContactsPairGatherQuad42
import Alias29ContactsPairGatherQuad43
import Alias29ContactsPairGatherQuad44
import Alias29ContactsPairGatherQuad45
import Alias29ContactsPairGatherQuad46
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf40 := sh7 packet400 packet401 packet402 packet403 packet404 packet405 packet406
theorem shelf40_ok (l : Nat) (hl : l ≤ 6) (i o : Bool) :
    agrees 16 2 0 l i o (shelf40 l i o) :=
  sh7_ok packet400_ok packet401_ok packet402_ok packet403_ok packet404_ok packet405_ok packet406_ok l hl i o
def shelf41 := sh6 packet410 packet411 packet412 packet413 packet414 packet415
theorem shelf41_ok (l : Nat) (hl : l ≤ 5) (i o : Bool) :
    agrees 16 2 1 l i o (shelf41 l i o) :=
  sh6_ok packet410_ok packet411_ok packet412_ok packet413_ok packet414_ok packet415_ok l hl i o
def shelf42 := sh5 packet420 packet421 packet422 packet423 packet424
theorem shelf42_ok (l : Nat) (hl : l ≤ 4) (i o : Bool) :
    agrees 16 2 2 l i o (shelf42 l i o) :=
  sh5_ok packet420_ok packet421_ok packet422_ok packet423_ok packet424_ok l hl i o
def shelf43 := sh4 packet430 packet431 packet432 packet433
theorem shelf43_ok (l : Nat) (hl : l ≤ 3) (i o : Bool) :
    agrees 16 2 3 l i o (shelf43 l i o) :=
  sh4_ok packet430_ok packet431_ok packet432_ok packet433_ok l hl i o
def shelf44 := sh3 packet440 packet441 packet442
theorem shelf44_ok (l : Nat) (hl : l ≤ 2) (i o : Bool) :
    agrees 16 2 4 l i o (shelf44 l i o) :=
  sh3_ok packet440_ok packet441_ok packet442_ok l hl i o
def shelf45 := sh2 packet450 packet451
theorem shelf45_ok (l : Nat) (hl : l ≤ 1) (i o : Bool) :
    agrees 16 2 5 l i o (shelf45 l i o) :=
  sh2_ok packet450_ok packet451_ok l hl i o
def shelf46 := sh1 packet460
theorem shelf46_ok (l : Nat) (hl : l ≤ 0) (i o : Bool) :
    agrees 16 2 6 l i o (shelf46 l i o) :=
  sh1_ok packet460_ok l hl i o
def block4 := blk7 shelf40 shelf41 shelf42 shelf43 shelf44 shelf45 shelf46
theorem block4_ok (e l : Nat) (h : e + l ≤ 6) (i o : Bool) :
    agrees 16 2 e l i o (block4 e l i o) :=
  blk7_ok shelf40_ok shelf41_ok shelf42_ok shelf43_ok shelf44_ok shelf45_ok shelf46_ok e l h i o
end Alias29.PairLite
