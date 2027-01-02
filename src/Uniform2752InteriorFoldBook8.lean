import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q8
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*21 2*22 23 27 2f 3b 45 2*4a 46 40 38 08"
def d : ℕ := eval% decW "34*21 2*22 23 27 2f 3b 45 2*4a 46 40 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "30*21:76554311 21:86554311 21:97554311 21:98754311 22:b98764311 22:87764311 23:987765311 27:888877665411 2f:7777777766554321 3b:66666666665555544311 45:555555555544433211 4a:4444444333211 4a:33332211 46:2211 40:11"
theorem valid' : valid 8 cap28 := by decide +kernel
theorem good' : good 8 cap28 u d xs = true := by decide +kernel
theorem book : Book 8 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q8
