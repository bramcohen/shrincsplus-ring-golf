import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q7
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0x1b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001c001c001d0020002800350040004600470044003f00380007
def d : ℕ := 0x1b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001c001c001d0020002800350040004600470044003f0000
noncomputable def xs := stream 7 cap28 u d (eval% unpackHeights 0x440586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586fc40586bc1680b0d78002c35e000b0d78002c31e0b05802c31e02c1602cc1602c1602c33e06c160b0c7806c01f867e4007e1af38fa82c05fac7e4019e91f700ef987e03dee87fd7)
theorem valid' : valid 7 cap28 := by decide +kernel
theorem good' : good 7 cap28 u d xs = true := by decide +kernel
theorem book : Book 7 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q7
