import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q6
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*15 16 17 18 1a 21 2f 3b 42 44 42 3e 38 06"
def d : ℕ := eval% decW "34*15 16 17 18 1a 21 2f 3b 42 44 42 3e 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "28*15:654311 2*15:664311 15:764311 15:a64311 15:a84311 16:ba85311 17:9875311 18:8765411 1a:87765411 21:7777777665421 2f:66666666666655554321 3b:555555555544443211 42:4444444333211 44:33332211 42:2211 3e:11"
theorem valid' : valid 6 cap28 := by decide +kernel
theorem good' : good 6 cap28 u d xs = true := by decide +kernel
theorem book : Book 6 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q6
