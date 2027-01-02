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
theorem shelf30_ok := sh7_ok packet300_ok packet301_ok packet302_ok packet303_ok packet304_ok packet305_ok packet306_ok
def shelf31 := sh6 packet310 packet311 packet312 packet313 packet314 packet315
theorem shelf31_ok := sh6_ok packet310_ok packet311_ok packet312_ok packet313_ok packet314_ok packet315_ok
def shelf32 := sh5 packet320 packet321 packet322 packet323 packet324
theorem shelf32_ok := sh5_ok packet320_ok packet321_ok packet322_ok packet323_ok packet324_ok
def shelf33 := sh4 packet330 packet331 packet332 packet333
theorem shelf33_ok := sh4_ok packet330_ok packet331_ok packet332_ok packet333_ok
def shelf34 := sh3 packet340 packet341 packet342
theorem shelf34_ok := sh3_ok packet340_ok packet341_ok packet342_ok
def shelf35 := sh2 packet350 packet351
theorem shelf35_ok := sh2_ok packet350_ok packet351_ok
def shelf36 := sh1 packet360
theorem shelf36_ok := sh1_ok packet360_ok
def block3 := blk7 shelf30 shelf31 shelf32 shelf33 shelf34 shelf35 shelf36
theorem block3_ok := blk7_ok shelf30_ok shelf31_ok shelf32_ok shelf33_ok shelf34_ok shelf35_ok shelf36_ok
end Alias29.PairLite
