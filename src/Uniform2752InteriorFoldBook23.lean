import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q23
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "28*8f 8e 8d 8c 2*8b 8c 8b 8c 8e 91 93 90 86 77 64 4f 38 17"
def d : ℕ := eval% decW "29*8f 8e 8d 8c 2*8b 8c 8b 8c 8e 91 93 90 86 77 64 4f 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "24*8f:bbbbbbb9887766655443211 2*8f:bbbbbbb9877766655443211 8f:bbbbbbb9887766655443211 8f:bbbbbbb9877766655443211 8e:bbbbbbb887766655443211 8d:bbbbbbb987766655443211 8c:bbbbbbb988776655443211 8b:bbbbbbb988776655443211 8b:bbbbbbba988776665543211 8c:bbbbbaa99888776665543211 8b:a999988877766655543211 8c:999988888777766655543211 8e:8888887777776666655443211 91:77777777776666665554443211 93:6666666666665555544433211 90:55555555554444333211 86:4444443332211 77:33332211 64:2211 4f:11"
theorem valid' : valid 23 cap28 := by decide +kernel
theorem good' : good 23 cap28 u d xs = true := by decide +kernel
theorem book : Book 23 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q23
