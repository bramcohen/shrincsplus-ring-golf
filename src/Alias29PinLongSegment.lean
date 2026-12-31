import Alias29ContactsEvents
import Alias29ContactsRun
import Alias29ContactsSegment
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Partial
set_option maxHeartbeats 900000
namespace Run
def first8 : Run → ℕ
 | dark => 8
 | initial _ => 0
 | joins i _ | visit i | send i => i
def finalBit8 : Run → ℕ
 | dark => 8
 | initial j | joins _ j => min (j+1) 8
 | visit i | send i => i+1
end Run
end Short2755.Primary.RootGame.Alias29.Reentry
