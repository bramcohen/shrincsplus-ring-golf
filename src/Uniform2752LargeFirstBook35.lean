import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q35
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x10b010b010b010b010b010b010b010b010b010b010b010b010b010a010a010a010a01090109010901080108010801080108010701060105010200fe00fb00f800f500f600f200f000f000ef00e800da00c400a9008a006900460023
def d : ℕ := 0x10b010b010b010b010b010b010b010b010b010b010b010b010b010b010a010a010a010a01090109010901080108010801080108010701060105010200fe00fb00f800f500f600f200f000f000ef00e800da00c400a9008a00690000
noncomputable def xs := stream 35 cap35 u d (eval% unpackHeights 0x2db5ea40db6bd481b6d7a9036daf5206db5ea40db6bd481b6d7a9036daf5206db5ea40db6bd481b6d7a9036daf5206db5ea40d96bd481bac7a903758f5206eb1ea40d96bd481bada750375b4ea06cb5ea40dd63cea06db5ea40db6cf481b6c77a40d96d3c81b2da790365b3d206bb1ea40d56bb481ac7c6a50350f95488681f67a14350fae41f9540bfbc61f20fca818f30f987c83ef2819f58f987c83eea06bda3e61f20fc81bf58f947de039e91f790ef947e43dee87fd7)

def K := bookCaps 35 cap35 u d
def C : ℕ → ℕ
  | 2 => 372
  | 3 => 512
  | 4 => 791
  | 5 => 1351
  | 6 => 2471
  | _ => 0

theorem scans_ok : good 35 cap35 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 35)) : Caps p K :=
  bookCaps_caps p valid35 (stream_book scans_ok)
theorem fits : checkWindows K C 35 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q35
