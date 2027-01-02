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
theorem shelf40_ok := sh7_ok packet400_ok packet401_ok packet402_ok packet403_ok packet404_ok packet405_ok packet406_ok
def shelf41 := sh6 packet410 packet411 packet412 packet413 packet414 packet415
theorem shelf41_ok := sh6_ok packet410_ok packet411_ok packet412_ok packet413_ok packet414_ok packet415_ok
def shelf42 := sh5 packet420 packet421 packet422 packet423 packet424
theorem shelf42_ok := sh5_ok packet420_ok packet421_ok packet422_ok packet423_ok packet424_ok
def shelf43 := sh4 packet430 packet431 packet432 packet433
theorem shelf43_ok := sh4_ok packet430_ok packet431_ok packet432_ok packet433_ok
def shelf44 := sh3 packet440 packet441 packet442
theorem shelf44_ok := sh3_ok packet440_ok packet441_ok packet442_ok
def shelf45 := sh2 packet450 packet451
theorem shelf45_ok := sh2_ok packet450_ok packet451_ok
def shelf46 := sh1 packet460
theorem shelf46_ok := sh1_ok packet460_ok
def block4 := blk7 shelf40 shelf41 shelf42 shelf43 shelf44 shelf45 shelf46
theorem block4_ok := blk7_ok shelf40_ok shelf41_ok shelf42_ok shelf43_ok shelf44_ok shelf45_ok shelf46_ok
end Alias29.PairLite
