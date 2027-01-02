import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q27
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "19*b5 8*b4 b3 b2 b1 af ae 2*ad ac ab ac ad ab a4 96 83 6c 53 38 1b"
def d : ℕ := eval% decW "20*b5 8*b4 b3 b2 b1 af ae 2*ad ac ab ac ad ab a4 96 83 6c 53 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "19*b5:bbbbbbbbb998877766555433211 b4:bbbbbbbb998877766555433211 2*b4:bbbbbbbbbb98877666555433211 5*b4:bbbbbbbbb998877666555433211 b3:bbbbbbbb998877666555433211 b2:bbbbbbbbb99877666555433211 b1:bbbbbbbbba9877666555433211 af:bbbbbbbba9877666555433211 ae:bbbbbbbba99887766655443211 ad:bbbbbbaa998877766655443211 ad:bbbbbaa99888877766655443211 ac:aa999998888777666655443211 ab:99988888777776666555443211 ac:8888888777777766665555443211 ad:7777777777666666555554433211 ab:6666666666655555544433211 a4:55555555554444332211 96:4444443332211 83:33332211 6c:2211 53:11"
theorem valid' : valid 27 cap28 := by decide +kernel
theorem good' : good 27 cap28 u d xs = true := by decide +kernel
theorem book : Book 27 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q27
