import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q26
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0xab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00aa00a900a700a600a500a400a300a300a200a200a300a500a5009f00920080006a00520038001a
def d : ℕ := 0xab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00aa00a900a700a600a500a400a300a300a200a200a300a500a5009f00920080006a00520000
noncomputable def xs := stream 26 cap28 u d (eval% unpackHeights 0x13dad2819ed6940cf6b4a067b5a5033dad2819ed6940cf6b4a067b5a5033dad2819ed6940cf6b4a067b5a5033dad2819ed6940cf6b4a067b5a5033dad2819ed6940cf6b4a0661f16940cc3e2d2819ad9a40cd6cd2066b6690335b34219ad9a10cb6cd0866b5684335a4c21a4fd650340f80ca0671f42540ca3eaca81907d765402ff3bd28063dcc3f3a8067ce3e51f7900d7ac7c83eea06fd63e51f9039e91f750ef947e43dee87fd7)
theorem valid' : valid 26 cap28 := by decide +kernel
theorem good' : good 26 cap28 u d xs = true := by decide +kernel
theorem book : Book 26 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q26
