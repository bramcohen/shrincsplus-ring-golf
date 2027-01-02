import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q21
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "28*7e 2*7d 7c 2*7b 7c 7b 7c 7f 84 88 86 7e 71 60 4d 38 15"
def d : ℕ := eval% decW "29*7e 2*7d 7c 2*7b 7c 7b 7c 7f 84 88 86 7e 71 60 4d 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "28*7e:bbbbbb987776655443211 7d:bbbbb987776655443211 7d:bbbbbbb98776655443211 7c:bbbbbb98776655443211 7b:bbbbbb98877665543211 7b:bbbbbba98877665543211 7c:bbbbbba988877665543211 7b:a9999887777665543211 7c:9999988877776665543211 7f:888888888777666655543211 84:77777777777666666555443211 88:6666666666665555544433211 86:5555555554444333211 7e:4444443332211 71:33332211 60:2211 4d:11"
theorem valid' : valid 21 cap28 := by decide +kernel
theorem good' : good 21 cap28 u d xs = true := by decide +kernel
theorem book : Book 21 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q21
