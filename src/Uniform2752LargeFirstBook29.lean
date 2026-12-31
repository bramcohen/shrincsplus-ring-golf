import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q29
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0xca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00c900c900c900c900c900c900c900c800c700c500c300c200c000bf00bf00bd00bc00bc00bc00b900b000a0008b00720057003a001d
def d : ℕ := 0xca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00ca00c900c900c900c900c900c900c900c800c700c500c300c200c000bf00bf00bd00bc00bc00bc00b900b000a0008b007200570000
noncomputable def xs := stream 29 cap29 u d (eval% unpackHeights 0x29b59d10d36b3a21a6d674434dace8869b59d10d36b3a21a6d674434dace8869b59d10d03e2ce8868b99d10d16d3a21a2da744345b4e8868b69d10d16d3a21a2da744345b4e8868b69d10cf6d3a21a6d6744345b4e8868b69d10d16d3a21a2da950d16d4a867b6a5433db52a19ed6950ce3e2ae88681f52910cc3ec5221947d76910c83ebbd2205fc728fbba2063dca3e41f7900cf987ce3ef281af50f987dd40dfac7c83f4073d03e41f50ef947e43dee87fd7)

def K := bookCaps 29 cap29 u d
def C : ℕ → ℕ
  | 2 => 289
  | 3 => 405
  | 4 => 637
  | 5 => 1101
  | 6 => 2029
  | _ => 0

theorem scans_ok : good 29 cap29 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 29)) : Caps p K :=
  bookCaps_caps p valid29 (stream_book scans_ok)
theorem fits : checkWindows K C 29 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q29
