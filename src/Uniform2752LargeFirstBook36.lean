import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q36
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x11601160116011601160116011601160116011601160116011601160116011601150115011401140113011301130113011301120111010f010c01090105010200ff00ff00fb00f900f900f800f100e100ca00ae008e006c00480024
def d : ℕ := 0x116011601160116011601160116011601160116011601160116011601160116011601150115011401140113011301130113011301120111010f010c01090105010200ff00ff00fb00f900f900f800f100e100ca00ae008e006c0000
noncomputable def xs := stream 36 cap36 u d (eval% unpackHeights 0x5f6d5206fb6a9037db5481bedaa40df6d5206fb6a9037db5481bedaa40df6d5206fb6a9037db5481bedaa40df63d481bec7a9037d8f5206fb1ea40db6bd481bec7a903758f5206fb1ea40dd63d481bad7a90375af5206eb5d7903758f3c81b6c79e40db63cf206cb69e40d96b3c81b2daa40d43e53481a87daa50348f8ef4a06a1f620fbca017f7730fb907d4031e71f28f987de1033eb1f40f907e5035ee1f38f907d40dfb47ca3f2873ce3e41f90ef947e43dee87fd7)

def K := bookCaps 36 cap36 u d
def C : ℕ → ℕ
  | 2 => 386
  | 3 => 530
  | 4 => 818
  | 5 => 1394
  | 6 => 2546
  | _ => 0

theorem scans_ok : good 36 cap36 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 36)) : Caps p K :=
  bookCaps_caps p valid36 (stream_book scans_ok)
theorem fits : checkWindows K C 36 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q36
