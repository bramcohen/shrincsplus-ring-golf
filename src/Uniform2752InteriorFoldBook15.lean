import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q15
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*4e 4f 50 51 55 5c 64 68 66 5f 54 47 38 0f"
def d : ℕ := eval% decW "34*4e 4f 50 51 55 5c 64 68 66 5f 54 47 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "25*4e:bb8877665443211 3*4e:bb9877665443211 4e:bbb877665443211 4e:bbb987665443211 4e:bbb987765543211 4e:bbb988765543211 4e:bba988766543211 4f:bba9988766543211 50:a998887766543211 51:9888777666544311 55:8888877776665544311 5c:7777777776666655443311 64:66666666666555554443211 68:5555555554444433211 66:4444443332211 5f:33332211 54:2211 47:11"
theorem valid' : valid 15 cap28 := by decide +kernel
theorem good' : good 15 cap28 u d xs = true := by decide +kernel
theorem book : Book 15 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q15
