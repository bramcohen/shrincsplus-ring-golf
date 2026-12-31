import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q4
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000d000f001600230031003a003e003e003c00380004
def d : ℕ := 0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000d000f001600230031003a003e003e003c0000
noncomputable def xs := stream 4 cap28 u d (eval% unpackHeights 0x202c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c3be02c39e0b0586bc09e0b0d782c09e18f05805f0cf86c0582c15e51f4160b05fa47e0d80cf50fc1b0ef987e03dee87fd7)
theorem valid' : valid 4 cap28 := by decide +kernel
theorem good' : good 4 cap28 u d xs = true := by decide +kernel
theorem book : Book 4 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q4
