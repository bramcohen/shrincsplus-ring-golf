import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q17
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "30*5e 3*5d 2*5e 5f 63 6a 70 72 6e 65 58 49 38 11"
def d : ℕ := eval% decW "31*5e 3*5d 2*5e 5f 63 6a 70 72 6e 65 58 49 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "27*5e:bb988776655443211 2*5e:bbb88776655443211 5e:bbb98776655443211 5d:bb98877655443211 5d:bbba9887765443211 5d:bbb99887765443211 5e:bbba98877765543211 5e:a9988777765543211 5f:998887777665543211 63:888888777766655543311 6a:777777777766666555443211 70:66666666665555544433211 72:5555555554444333211 6e:4444443332211 65:33332211 58:2211 49:11"
theorem valid' : valid 17 cap28 := by decide +kernel
theorem good' : good 17 cap28 u d xs = true := by decide +kernel
theorem book : Book 17 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q17
