import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q14
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*47 48 49 4b 4e 55 5e 63 62 5c 52 46 38 0e"
def d : ℕ := eval% decW "34*47 48 49 4b 4e 55 5e 63 62 5c 52 46 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "27*47:b9887765543211 47:bb887765543211 47:bb987765543211 47:bbb87765543211 47:bbb98765543211 47:bba98765543211 47:bba98776543211 48:bba998776543211 49:a99888766543211 4b:9988877766544311 4e:88877776665544311 55:777777776666655443311 5e:66666666666655554443211 63:5555555554444433211 62:4444443332211 5c:33332211 52:2211 46:11"
theorem valid' : valid 14 cap28 := by decide +kernel
theorem good' : good 14 cap28 u d xs = true := by decide +kernel
theorem book : Book 14 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q14
