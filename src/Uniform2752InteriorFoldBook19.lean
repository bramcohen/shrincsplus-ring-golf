import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q19
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "23*6c 6*6d 2*6c 2*6b 6c 6d 6e 71 77 2*7c 76 6b 5c 4b 38 13"
def d : ℕ := eval% decW "24*6c 6*6d 2*6c 2*6b 6c 6d 6e 71 77 2*7c 76 6b 5c 4b 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "23*6c:bbbb988776655443211 6d:bbbbb988776655443211 6d:bbbb887776655443211 4*6d:bbbb987776655443211 6c:bbba88776655443211 6c:bbbbb98776655443211 6b:bbba98877655443211 6b:bbbba98877665443211 6c:bbbba998877665443211 6d:aaaa9888777665443211 6e:99888877776655443211 71:8888887777666655443211 77:7777777777666665554443211 7c:666666666666555544433211 7c:5555555555444333211 76:4444443332211 6b:33332211 5c:2211 4b:11"
theorem valid' : valid 19 cap28 := by decide +kernel
theorem good' : good 19 cap28 u d xs = true := by decide +kernel
theorem book : Book 19 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q19
