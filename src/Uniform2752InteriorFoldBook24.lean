import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q24
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "28*97 96 95 94 2*93 94 2*93 95 98 99 95 8a 7a 66 50 38 18"
def d : ℕ := eval% decW "29*97 96 95 94 2*93 94 2*93 95 98 99 95 8a 7a 66 50 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "22*97:bbbbbbbbb887776655443211 2*97:bbbbbbbb9887776655443211 97:bbbbbbbbb887766655443211 2*97:bbbbbbbb9887766655443211 97:bbbbbbbbb887766655443211 96:bbbbbbbb887766655443211 95:bbbbbbbb987776655443211 94:bbbbbbbb988766655443211 93:bbbbbbbb988776655443211 93:bbbbbbbba988776655443211 94:bbbbbbaa99887776655543211 93:a9999888877766655443211 93:999888888777666655443211 95:88888888777776666555443211 98:777777777777666655554433211 99:6666666666655555544433211 95:55555555554444333211 8a:4444443332211 7a:33332211 66:2211 50:11"
theorem valid' : valid 24 cap28 := by decide +kernel
theorem good' : good 24 cap28 u d xs = true := by decide +kernel
theorem book : Book 24 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q24
