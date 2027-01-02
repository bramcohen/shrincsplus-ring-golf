import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q9
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*26 27 28 29 2d 35 41 4a 4e 4d 48 41 38 09"
def d : ℕ := eval% decW "34*26 27 28 29 2d 35 41 4a 4e 4d 48 41 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "26*26:976554311 4*26:b76554311 26:b96554311 26:ba7554311 26:b97654311 27:bb98764311 28:a987764311 29:9877654311 2d:8888876654311 35:77777777666554311 41:666666666665555444311 4a:555555555444433211 4e:4444444333211 4d:33332211 48:2211 41:11"
theorem valid' : valid 9 cap28 := by decide +kernel
theorem good' : good 9 cap28 u d xs = true := by decide +kernel
theorem book : Book 9 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q9
