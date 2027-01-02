import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q16
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*56 2*57 58 5c 62 6a 6d 6a 62 56 48 38 10"
def d : ℕ := eval% decW "34*56 2*57 58 5c 62 6a 6d 6a 62 56 48 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "28*56:bb98876665443211 56:bbb8876665443211 56:bbb9876665443211 56:bbb9887665443211 56:bba9887665443211 56:bba9887765443211 57:bba99887765543211 57:9988877665543211 58:99888777665543211 5c:88888877776665543311 62:7777777776666555443211 6a:666666666666555554443211 6d:5555555554444333211 6a:4444443332211 62:33332211 56:2211 48:11"
theorem valid' : valid 16 cap28 := by decide +kernel
theorem good' : good 16 cap28 u d xs = true := by decide +kernel
theorem book : Book 16 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q16
