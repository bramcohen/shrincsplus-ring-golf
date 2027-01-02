import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q26
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "26*ab aa a9 a7 a6 a5 a4 2*a3 2*a2 a3 2*a5 9f 92 80 6a 52 38 1a"
def d : ℕ := eval% decW "27*ab aa a9 a7 a6 a5 a4 2*a3 2*a2 a3 2*a5 9f 92 80 6a 52 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "19*ab:bbbbbbbb998877766655443211 2*ab:bbbbbbba998877766655443211 3*ab:bbbbbbb9988877666555443211 2*ab:bbbbbbb9988877666555433211 aa:bbbbbb9988877666555433211 a9:bbbbbbb998877666555433211 a7:bbbbbbb99877766555433211 a6:bbbbbbbbbb887766655443211 a5:bbbbbbbbba987766655443211 a4:bbbbbbbbaa987776655443211 a3:bbbbbbaa99887776655443211 a3:bbbbbaa9999887776655443211 a2:aaa9999888877766655443211 a2:99998888888777666655443211 a3:888888887777776666555443211 a5:7777777777776666655554433211 a5:66666666666655555544433211 9f:55555555554444332211 92:4444443332211 80:33332211 6a:2211 52:11"
theorem valid' : valid 26 cap28 := by decide +kernel
theorem good' : good 26 cap28 u d xs = true := by decide +kernel
theorem book : Book 26 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q26
