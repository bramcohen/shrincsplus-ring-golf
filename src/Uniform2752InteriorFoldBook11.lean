import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q11
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*32 34 35 36 3a 41 4c 54 56 53 4c 43 38 0b"
def d : ℕ := eval% decW "34*32 34 35 36 3a 41 4c 54 56 53 4c 43 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "23*32:a8865543211 3*32:b8865543211 2*32:b9865543211 32:bb866543211 32:bbb66543211 32:bbb76543211 32:bbb86544311 32:bbb86554311 34:bbbba87654311 35:998876654311 36:988776554311 3a:888887766554311 41:777777776665544311 4c:6666666666665555443311 54:5555555555444433211 56:4444444332211 53:33332211 4c:2211 43:11"
theorem valid' : valid 11 cap28 := by decide +kernel
theorem good' : good 11 cap28 u d xs = true := by decide +kernel
theorem book : Book 11 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q11
