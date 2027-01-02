import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q12
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*39 3a 3b 3d 41 48 52 59 5a 56 4e 44 38 0c"
def d : ℕ := eval% decW "34*39 3a 3b 3d 41 48 52 59 5a 56 4e 44 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "28*39:b98765543211 39:bb8865543211 39:bbb875543211 2*39:bbb975543211 39:bba986543211 3a:bbb9986554311 3b:a998876554311 3d:99888776654311 41:8888777766554311 48:7777777766665544311 52:6666666666665554443311 59:5555555555444433211 5a:4444444332211 56:33332211 4e:2211 44:11"
theorem valid' : valid 12 cap28 := by decide +kernel
theorem good' : good 12 cap28 u d xs = true := by decide +kernel
theorem book : Book 12 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q12
