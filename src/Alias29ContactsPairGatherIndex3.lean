import Alias29ContactsPairGatherQuad30
import Alias29ContactsPairGatherQuad31
import Alias29ContactsPairGatherQuad32
import Alias29ContactsPairGatherQuad33
import Alias29ContactsPairGatherQuad34
import Alias29ContactsPairGatherQuad35
import Alias29ContactsPairGatherQuad36
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf30 := sh7 packet300 packet301 packet302 packet303 packet304 packet305 packet306
theorem shelf30_ok (l : Nat) (hl : l ≤ 6) (i o : Bool) :
    agrees 64 1 0 l i o (shelf30 l i o) :=
  sh7_ok packet300_ok packet301_ok packet302_ok packet303_ok packet304_ok packet305_ok packet306_ok l hl i o
def shelf31 := sh6 packet310 packet311 packet312 packet313 packet314 packet315
theorem shelf31_ok (l : Nat) (hl : l ≤ 5) (i o : Bool) :
    agrees 64 1 1 l i o (shelf31 l i o) :=
  sh6_ok packet310_ok packet311_ok packet312_ok packet313_ok packet314_ok packet315_ok l hl i o
def shelf32 := sh5 packet320 packet321 packet322 packet323 packet324
theorem shelf32_ok (l : Nat) (hl : l ≤ 4) (i o : Bool) :
    agrees 64 1 2 l i o (shelf32 l i o) :=
  sh5_ok packet320_ok packet321_ok packet322_ok packet323_ok packet324_ok l hl i o
def shelf33 := sh4 packet330 packet331 packet332 packet333
theorem shelf33_ok (l : Nat) (hl : l ≤ 3) (i o : Bool) :
    agrees 64 1 3 l i o (shelf33 l i o) :=
  sh4_ok packet330_ok packet331_ok packet332_ok packet333_ok l hl i o
def shelf34 := sh3 packet340 packet341 packet342
theorem shelf34_ok (l : Nat) (hl : l ≤ 2) (i o : Bool) :
    agrees 64 1 4 l i o (shelf34 l i o) :=
  sh3_ok packet340_ok packet341_ok packet342_ok l hl i o
def shelf35 := sh2 packet350 packet351
theorem shelf35_ok (l : Nat) (hl : l ≤ 1) (i o : Bool) :
    agrees 64 1 5 l i o (shelf35 l i o) :=
  sh2_ok packet350_ok packet351_ok l hl i o
def shelf36 := sh1 packet360
theorem shelf36_ok (l : Nat) (hl : l ≤ 0) (i o : Bool) :
    agrees 64 1 6 l i o (shelf36 l i o) :=
  sh1_ok packet360_ok l hl i o
def block3 := blk7 shelf30 shelf31 shelf32 shelf33 shelf34 shelf35 shelf36
theorem block3_ok (e l : Nat) (h : e + l ≤ 6) (i o : Bool) :
    agrees 64 1 e l i o (block3 e l i o) :=
  blk7_ok shelf30_ok shelf31_ok shelf32_ok shelf33_ok shelf34_ok shelf35_ok shelf36_ok e l h i o
end Alias29.PairLite
