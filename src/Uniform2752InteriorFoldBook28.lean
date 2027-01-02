import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q28
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "22*bf 4*be bd bc bb ba b8 b7 2*b6 4*b4 b2 a9 9a 86 6e 54 38 1c"
def d : ℕ := eval% decW "23*bf 4*be bd bc bb ba b8 b7 2*b6 4*b4 b2 a9 9a 86 6e 54 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "18*bf:bbbbbbbbbb988877766655433211 bf:bbbbbbbbba988877766655433211 bf:bbbbbbbbb9988777766655433211 2*bf:bbbbbbbbb9988777666655433211 be:bbbbbbbb9988777666655433211 be:bbbbbbbbbb988777766655433211 be:bbbbbbbbbb988777666655433211 be:bbbbbbbbb9988777666655433211 bd:bbbbbbbb9988777666655433211 bc:bbbbbbbbb988877766655433211 bb:bbbbbbbbbb98877766655433211 ba:bbbbbbbbbb99877766655433211 b8:bbbbbbbba99877766655433211 b7:bbbbbbbbaa99887766655433211 b6:bbbbbbaa9998887776655443211 b6:bbbbbaa999888877766655443211 b4:a9999888888777666555443211 b4:9999988888877777666555443211 b4:8888887777777766665554433211 b4:7777777777666666555554433211 b2:66666666666655555544333211 a9:5555555554444332211 9a:4444443332211 86:33332211 6e:2211 54:11"
theorem valid' : valid 28 cap28 := by decide +kernel
theorem good' : good 28 cap28 u d xs = true := by decide +kernel
theorem book : Book 28 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q28
