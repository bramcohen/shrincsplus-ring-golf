import Alias29ContactsPairGatherQuad10
import Alias29ContactsPairGatherQuad11
import Alias29ContactsPairGatherQuad12
import Alias29ContactsPairGatherQuad13
import Alias29ContactsPairGatherQuad14
import Alias29ContactsPairGatherQuad15
import Alias29ContactsPairGatherQuad16
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf10 := sh7 packet100 packet101 packet102 packet103 packet104 packet105 packet106
theorem shelf10_ok (l : Nat) (hl : l ≤ 6) (i o : Bool) :
    agrees 16 1 0 l i o (shelf10 l i o) :=
  sh7_ok packet100_ok packet101_ok packet102_ok packet103_ok packet104_ok packet105_ok packet106_ok l hl i o
def shelf11 := sh6 packet110 packet111 packet112 packet113 packet114 packet115
theorem shelf11_ok (l : Nat) (hl : l ≤ 5) (i o : Bool) :
    agrees 16 1 1 l i o (shelf11 l i o) :=
  sh6_ok packet110_ok packet111_ok packet112_ok packet113_ok packet114_ok packet115_ok l hl i o
def shelf12 := sh5 packet120 packet121 packet122 packet123 packet124
theorem shelf12_ok (l : Nat) (hl : l ≤ 4) (i o : Bool) :
    agrees 16 1 2 l i o (shelf12 l i o) :=
  sh5_ok packet120_ok packet121_ok packet122_ok packet123_ok packet124_ok l hl i o
def shelf13 := sh4 packet130 packet131 packet132 packet133
theorem shelf13_ok (l : Nat) (hl : l ≤ 3) (i o : Bool) :
    agrees 16 1 3 l i o (shelf13 l i o) :=
  sh4_ok packet130_ok packet131_ok packet132_ok packet133_ok l hl i o
def shelf14 := sh3 packet140 packet141 packet142
theorem shelf14_ok (l : Nat) (hl : l ≤ 2) (i o : Bool) :
    agrees 16 1 4 l i o (shelf14 l i o) :=
  sh3_ok packet140_ok packet141_ok packet142_ok l hl i o
def shelf15 := sh2 packet150 packet151
theorem shelf15_ok (l : Nat) (hl : l ≤ 1) (i o : Bool) :
    agrees 16 1 5 l i o (shelf15 l i o) :=
  sh2_ok packet150_ok packet151_ok l hl i o
def shelf16 := sh1 packet160
theorem shelf16_ok (l : Nat) (hl : l ≤ 0) (i o : Bool) :
    agrees 16 1 6 l i o (shelf16 l i o) :=
  sh1_ok packet160_ok l hl i o
def block1 := blk7 shelf10 shelf11 shelf12 shelf13 shelf14 shelf15 shelf16
theorem block1_ok (e l : Nat) (h : e + l ≤ 6) (i o : Bool) :
    agrees 16 1 e l i o (block1 e l i o) :=
  blk7_ok shelf10_ok shelf11_ok shelf12_ok shelf13_ok shelf14_ok shelf15_ok shelf16_ok e l h i o
end Alias29.PairLite
