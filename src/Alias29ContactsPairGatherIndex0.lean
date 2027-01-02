import Alias29ContactsPairGatherQuad00
import Alias29ContactsPairGatherQuad01
import Alias29ContactsPairGatherQuad02
import Alias29ContactsPairGatherQuad03
import Alias29ContactsPairGatherQuad04
import Alias29ContactsPairGatherQuad05
import Alias29ContactsPairGatherQuad06
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf00 := sh7 packet000 packet001 packet002 packet003 packet004 packet005 packet006
theorem shelf00_ok (l : Nat) (hl : l ≤ 6) (i o : Bool) :
    agrees 16 0 0 l i o (shelf00 l i o) :=
  sh7_ok packet000_ok packet001_ok packet002_ok packet003_ok packet004_ok packet005_ok packet006_ok l hl i o
def shelf01 := sh6 packet010 packet011 packet012 packet013 packet014 packet015
theorem shelf01_ok (l : Nat) (hl : l ≤ 5) (i o : Bool) :
    agrees 16 0 1 l i o (shelf01 l i o) :=
  sh6_ok packet010_ok packet011_ok packet012_ok packet013_ok packet014_ok packet015_ok l hl i o
def shelf02 := sh5 packet020 packet021 packet022 packet023 packet024
theorem shelf02_ok (l : Nat) (hl : l ≤ 4) (i o : Bool) :
    agrees 16 0 2 l i o (shelf02 l i o) :=
  sh5_ok packet020_ok packet021_ok packet022_ok packet023_ok packet024_ok l hl i o
def shelf03 := sh4 packet030 packet031 packet032 packet033
theorem shelf03_ok (l : Nat) (hl : l ≤ 3) (i o : Bool) :
    agrees 16 0 3 l i o (shelf03 l i o) :=
  sh4_ok packet030_ok packet031_ok packet032_ok packet033_ok l hl i o
def shelf04 := sh3 packet040 packet041 packet042
theorem shelf04_ok (l : Nat) (hl : l ≤ 2) (i o : Bool) :
    agrees 16 0 4 l i o (shelf04 l i o) :=
  sh3_ok packet040_ok packet041_ok packet042_ok l hl i o
def shelf05 := sh2 packet050 packet051
theorem shelf05_ok (l : Nat) (hl : l ≤ 1) (i o : Bool) :
    agrees 16 0 5 l i o (shelf05 l i o) :=
  sh2_ok packet050_ok packet051_ok l hl i o
def shelf06 := sh1 packet060
theorem shelf06_ok (l : Nat) (hl : l ≤ 0) (i o : Bool) :
    agrees 16 0 6 l i o (shelf06 l i o) :=
  sh1_ok packet060_ok l hl i o
def block0 := blk7 shelf00 shelf01 shelf02 shelf03 shelf04 shelf05 shelf06
theorem block0_ok (e l : Nat) (h : e + l ≤ 6) (i o : Bool) :
    agrees 16 0 e l i o (block0 e l i o) :=
  blk7_ok shelf00_ok shelf01_ok shelf02_ok shelf03_ok shelf04_ok shelf05_ok shelf06_ok e l h i o
end Alias29.PairLite
