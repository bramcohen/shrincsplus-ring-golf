import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q22
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "28*86 2*85 84 83 82 2*83 84 87 8b 8e 8b 82 74 62 4e 38 16"
def d : ℕ := eval% decW "29*86 2*85 84 83 82 2*83 84 87 8b 8e 8b 82 74 62 4e 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "23*86:bbbbbbb987776655443211 2*86:bbbbbbb887776655443211 2*86:bbbbbbb887766655443211 86:bbbbbbb987766655443211 85:bbbbbb987766655443211 85:bbbbbbbb88776655443211 84:bbbbbba98776655443211 83:bbbbbba98777665443211 82:bbbbbb998777665543211 83:bbbbbbba988777665543211 83:aaa9999887776665543211 84:99999888877766665543211 87:8888888877777666655443211 8b:77777777777666665555443211 8e:6666666666665555544433211 8b:5555555554444333211 82:4444443332211 74:33332211 62:2211 4e:11"
theorem valid' : valid 22 cap28 := by decide +kernel
theorem good' : good 22 cap28 u d xs = true := by decide +kernel
theorem book : Book 22 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q22
