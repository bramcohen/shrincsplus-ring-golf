import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q7
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*1b 2*1c 1d 20 28 35 40 46 47 44 3f 38 07"
def d : ℕ := eval% decW "34*1b 2*1c 1d 20 28 35 40 46 47 44 3f 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "27*1b:6554311 1b:7554311 3*1b:7654311 1b:9754311 1b:9864311 1c:b9864311 1c:8775311 1d:98775411 20:8887765411 28:777777776655421 35:66666666666655544321 40:555555555544443211 46:4444444333211 47:33332211 44:2211 3f:11"
theorem valid' : valid 7 cap28 := by decide +kernel
theorem good' : good 7 cap28 u d xs = true := by decide +kernel
theorem book : Book 7 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q7
