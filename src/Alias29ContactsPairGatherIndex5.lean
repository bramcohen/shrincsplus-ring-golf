import Alias29ContactsPairGatherQuad50
import Alias29ContactsPairGatherQuad51
import Alias29ContactsPairGatherQuad52
import Alias29ContactsPairGatherQuad53
import Alias29ContactsPairGatherQuad54
import Alias29ContactsPairGatherQuad55
import Alias29ContactsPairGatherQuad56
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf50 := sh7 packet500 packet501 packet502 packet503 packet504 packet505 packet506
theorem shelf50_ok := sh7_ok packet500_ok packet501_ok packet502_ok packet503_ok packet504_ok packet505_ok packet506_ok
def shelf51 := sh6 packet510 packet511 packet512 packet513 packet514 packet515
theorem shelf51_ok := sh6_ok packet510_ok packet511_ok packet512_ok packet513_ok packet514_ok packet515_ok
def shelf52 := sh5 packet520 packet521 packet522 packet523 packet524
theorem shelf52_ok := sh5_ok packet520_ok packet521_ok packet522_ok packet523_ok packet524_ok
def shelf53 := sh4 packet530 packet531 packet532 packet533
theorem shelf53_ok := sh4_ok packet530_ok packet531_ok packet532_ok packet533_ok
def shelf54 := sh3 packet540 packet541 packet542
theorem shelf54_ok := sh3_ok packet540_ok packet541_ok packet542_ok
def shelf55 := sh2 packet550 packet551
theorem shelf55_ok := sh2_ok packet550_ok packet551_ok
def shelf56 := sh1 packet560
theorem shelf56_ok := sh1_ok packet560_ok
def block5 := blk7 shelf50 shelf51 shelf52 shelf53 shelf54 shelf55 shelf56
theorem block5_ok := blk7_ok shelf50_ok shelf51_ok shelf52_ok shelf53_ok shelf54_ok shelf55_ok shelf56_ok
end Alias29.PairLite
