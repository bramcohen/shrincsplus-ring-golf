import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q20
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "24*75 4*76 2*75 74 2*73 2*74 75 78 7d 82 81 7a 6e 5e 4c 38 14"
def d : ℕ := eval% decW "25*75 4*76 2*75 74 2*73 2*74 75 78 7d 82 81 7a 6e 5e 4c 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "16*75:bbbbbb88766655443211 4*75:bbbbbb98766655443211 4*75:bbbbbb88766655443211 76:bbbbbbb88766655443211 2*76:bbbbb988776655443211 76:bbbbbb88776655443211 75:bbbbb88776655443211 75:bbbbbb98766655443211 74:bbbbb98866655443211 73:bbbbba9776655443211 73:bbbbbba8777655443211 74:bbbbbba98777665443211 74:aaa99988776655443211 75:999998887766655443211 78:88888888777766655443211 7d:7777777777766666554443211 82:6666666666666555554433211 81:5555555555444333211 7a:4444443332211 6e:33332211 5e:2211 4c:11"
theorem valid' : valid 20 cap28 := by decide +kernel
theorem good' : good 20 cap28 u d xs = true := by decide +kernel
theorem book : Book 20 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q20
