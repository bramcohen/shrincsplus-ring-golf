import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q18
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "30*65 3*64 2*65 66 6b 71 77 78 72 68 5a 4a 38 12"
def d : ℕ := eval% decW "31*65 3*64 2*65 66 6b 71 77 78 72 68 5a 4a 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "27*65:bbb988776655443211 2*65:bbbb88776655443211 65:bbbb98776655443211 64:bbb98877655443211 64:bbbba9877665443211 64:bbba99877765443211 65:bbbb998877765543211 65:aa9888777665543211 66:9998887776665543211 6b:88888888777766655443211 71:777777777666665554443211 77:666666666655555544433211 78:5555555555444333211 72:444443332211 68:33332211 5a:2211 4a:11"
theorem valid' : valid 18 cap28 := by decide +kernel
theorem good' : good 18 cap28 u d xs = true := by decide +kernel
theorem book : Book 18 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q18
