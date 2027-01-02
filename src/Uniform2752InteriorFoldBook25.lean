import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q25
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "28*a0 9f 9e 9d 9c 9b 9c 2*9b 9d 2*9f 9a 8e 7d 68 51 38 19"
def d : ℕ := eval% decW "29*a0 9f 9e 9d 9c 9b 9c 2*9b 9d 2*9f 9a 8e 7d 68 51 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "28*a0:bbbbbbbbb9877766655443211 9f:bbbbbbbb9877766655443211 9e:bbbbbbbbb887766655443211 9d:bbbbbbbba987776655443211 9c:bbbbbbbaa987776655443211 9b:bbbbbbaa9887776655443211 9c:bbbbbaaa999887776655443211 9b:a99998888877766655443211 9b:9999888888777666655443211 9d:888888877777776666555443211 9f:777777777766666655554433211 9f:6666666666655555544433211 9a:55555555554444332211 8e:4444443332211 7d:33332211 68:2211 51:11"
theorem valid' : valid 25 cap28 := by decide +kernel
theorem good' : good 25 cap28 u d xs = true := by decide +kernel
theorem book : Book 25 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q25
