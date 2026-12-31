import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q30
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0xd500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d400d400d400d400d400d400d400d300d200d100d000ce00cc00ca00c800c800c600c500c500c400c100b700a600900076005a003c001e
def d : ℕ := 0xd500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d400d400d400d400d400d400d400d300d200d100d000ce00cc00ca00c800c800c600c500c500c400c100b700a600900076005a0000
noncomputable def xs := stream 30 cap30 u d (eval% unpackHeights 0x536d4a869b6a5434db52a1a6da950d36d4a869b6a5434db52a1a6da950d36d4a869b6a5434db52a1a6da950d36d4a869b6a5434db52a1a6da950d36d4a869b6a54345b52a1a6da950d36d4a869b6a5434d8f4a868b5e950d16bd2a19ed7a5433daebaa1a2da950d36b4a8671f16950ce3e932a1987ca5d10ca3e3d488651f1dde440bfae51f77440c7b947ca3ef0819f30f9c7c83f281af48f987de40dfb07c83f4073d03e41f50ef947e43dee87fd7)

def K := bookCaps 30 cap30 u d
def C : ℕ → ℕ
  | 2 => 303
  | 3 => 423
  | 4 => 663
  | 5 => 1143
  | 6 => 2103
  | _ => 0

theorem scans_ok : good 30 cap30 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 30)) : Caps p K :=
  bookCaps_caps p valid30 (stream_book scans_ok)
theorem fits : checkWindows K C 30 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q30
