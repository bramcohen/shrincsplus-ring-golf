import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q37
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x123012301230123012301230123012301230123012201220122012201220122012101210120012001200120011f011f011f011e011c011901160113010f010b01080109010501020102010000f800e800d000b30092006f004a0025
def d : ℕ := 0x1230123012301230123012301230123012301230123012201220122012201220122012101210120012001200120011f011f011f011e011c011901160113010f010b01080109010501020102010000f800e800d000b30092006f0000
noncomputable def xs := stream 37 cap37 u d (eval% unpackHeights 0x2fb5ea40df6bd481bed7a9037daf5206fb5ea40df6bd481bed7a9037daf5206fb5ea40df6bd481bad7a9037daf5206fb5ea40df6bd481bed7a9037daf5206eb5ea40df6bd481bad7a9037db3d206fb67a40df6cf481b6d77a40dd6bbd206fb2779036db3bc81b2d9de40d963bd206db27a40da3e15481ac7ca690350fb4ba81a87d9e940d83e3907e7500bf907dca3e41f7900c7987ca3e61f20fc8067d83e71f28fba01af68fa07c83f006fda3e51f710e7a87e90ef947e43dee87fd7)

def K := bookCaps 37 cap37 u d
def C : ℕ → ℕ
  | 2 => 401
  | 3 => 549
  | 4 => 845
  | 5 => 1437
  | 6 => 2621
  | _ => 0

theorem scans_ok : good 37 cap37 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 37)) : Caps p K :=
  bookCaps_caps p valid37 (stream_book scans_ok)
theorem fits : checkWindows K C 37 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q37
