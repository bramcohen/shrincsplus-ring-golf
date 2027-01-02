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
theorem shelf10_ok := sh7_ok packet100_ok packet101_ok packet102_ok packet103_ok packet104_ok packet105_ok packet106_ok
def shelf11 := sh6 packet110 packet111 packet112 packet113 packet114 packet115
theorem shelf11_ok := sh6_ok packet110_ok packet111_ok packet112_ok packet113_ok packet114_ok packet115_ok
def shelf12 := sh5 packet120 packet121 packet122 packet123 packet124
theorem shelf12_ok := sh5_ok packet120_ok packet121_ok packet122_ok packet123_ok packet124_ok
def shelf13 := sh4 packet130 packet131 packet132 packet133
theorem shelf13_ok := sh4_ok packet130_ok packet131_ok packet132_ok packet133_ok
def shelf14 := sh3 packet140 packet141 packet142
theorem shelf14_ok := sh3_ok packet140_ok packet141_ok packet142_ok
def shelf15 := sh2 packet150 packet151
theorem shelf15_ok := sh2_ok packet150_ok packet151_ok
def shelf16 := sh1 packet160
theorem shelf16_ok := sh1_ok packet160_ok
def block1 := blk7 shelf10 shelf11 shelf12 shelf13 shelf14 shelf15 shelf16
theorem block1_ok := blk7_ok shelf10_ok shelf11_ok shelf12_ok shelf13_ok shelf14_ok shelf15_ok shelf16_ok
end Alias29.PairLite
