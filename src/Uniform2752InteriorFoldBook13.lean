import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q13
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*40 41 42 44 47 4f 58 2*5e 59 50 45 38 0d"
def d : ℕ := eval% decW "34*40 41 42 44 47 4f 58 2*5e 59 50 45 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "25*40:b887765543211 3*40:b987765543211 40:bb87765543211 40:bb98765543211 40:bbb9766543211 40:bba9876543211 40:bb99876543211 41:bba99876643211 42:a9988776654311 44:998887766554311 47:8887777666544311 4f:777777777666665544311 58:6666666666655554443211 5e:5555555555444433211 5e:4444443332211 59:33332211 50:2211 45:11"
theorem valid' : valid 13 cap28 := by decide +kernel
theorem good' : good 13 cap28 u d xs = true := by decide +kernel
theorem book : Book 13 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q13
