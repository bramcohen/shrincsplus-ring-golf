import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q10
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := eval% decW "33*2c 2d 2e 30 34 3b 47 4f 52 50 4a 42 38 0a"
def d : ℕ := eval% decW "34*2c 2d 2e 30 34 3b 47 4f 52 50 4a 42 00"
def xs : List (List ℕ × List ℕ) := eval% decXs "26*2c:9876543311 2*2c:b876543311 2*2c:bb76543311 2c:bb76554311 2c:bb86554311 2c:bb97654311 2d:bbb87654311 2e:a9987654311 30:998876654311 34:88877766554311 3b:77777766665554311 47:6666666666666555443311 4f:555555555444433211 52:4444444333211 50:33332211 4a:2211 42:11"
theorem valid' : valid 10 cap28 := by decide +kernel
theorem good' : good 10 cap28 u d xs = true := by decide +kernel
theorem book : Book 10 cap28 u d := witnessed good'
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q10
