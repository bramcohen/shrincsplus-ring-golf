import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q31
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0xdf00df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00de00de00de00de00de00de00dd00dd00dd00dd00dd00db00d900d700d500d300d100d100cf00ce00cd00cd00c900be00ac0095007a005d003e001f
def d : ℕ := 0xdf00df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00de00de00de00de00de00de00dd00dd00dd00dd00dd00db00d900d700d500d300d100d100cf00ce00cd00cd00c900be00ac0095007a005d0000
noncomputable def xs := stream 31 cap31 u d (eval% unpackHeights 0x2ab6a54355b52a1aada950d56d4a86ab6a54355b52a1aada950d56d4a86ab6a54355b52a1aada950d56d4a86ab6a54355b52a1aada950d56d4a869b6a54355b52a1aada950d56d4a86ab6a54355b52a1a2ea950d563d2a1aac7a543558f4a869b5e950cf6bd2a1a2da950d36b4a8681f1a550ce3eb50a1947d79744328faef3a205fd730fcf0818f20f947c83e41f540cf987ce3e41f940d7ac7cc3ef206fd63e51fa039e81f790ef947e43dee87fd7)

def K := bookCaps 31 cap31 u d
def C : ℕ → ℕ
  | 2 => 316
  | 3 => 440
  | 4 => 688
  | 5 => 1184
  | 6 => 2176
  | _ => 0

theorem scans_ok : good 31 cap31 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 31)) : Caps p K :=
  bookCaps_caps p valid31 (stream_book scans_ok)
theorem fits : checkWindows K C 31 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q31
