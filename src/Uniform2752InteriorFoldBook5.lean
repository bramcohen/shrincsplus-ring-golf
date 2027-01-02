import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q5
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*10 2*11 12 14 1b 29 36 3e 41 40 3d 38 05"
def d : ℕ := eval% decW "34*10 2*11 12 14 1b 29 36 3e 41 40 3d 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "31*10:64311 10:b4311 10:b5311 11:ba6311 11:86411 12:886511 14:8776521 1b:777777665431 29:6666666666665554421 36:555555555544443311 3e:4444444333211 41:33332211 40:2211 3d:11"
theorem valid' : valid 5 cap28 := by decide +kernel
theorem good' : good 5 cap28 u d xs = true := by decide +kernel
theorem book : Book 5 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q5
