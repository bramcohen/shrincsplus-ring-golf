import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q4
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "35*0c 0d 0f 16 23 31 3a 2*3e 3c 38 04"
def d : ℕ := eval% decW "36*0c 0d 0f 16 23 31 3a 2*3e 3c 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "32*0c:4311 0c:5311 0c:7311 0c:7511 0d:97611 0f:886531 16:77777766531 23:66666666665554421 31:555555555554443311 3a:4444444333211 3e:33332211 3e:2211 3c:11"
theorem valid' : valid 4 cap28 := by decide +kernel
theorem good' : good 4 cap28 u d xs = true := by decide +kernel
theorem book : Book 4 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q4
