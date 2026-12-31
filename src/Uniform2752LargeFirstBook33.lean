import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q33
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0xf400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f300f300f300f300f300f200f200f200f200f100f000ee00eb00e800e600e300e400e000de00de00dd00d800cc00b8009f0082006300420021
def d : ℕ := 0xf400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f300f300f300f300f300f200f200f200f200f100f000ee00eb00e800e600e300e400e000de00de00dd00d800cc00b8009f008200630000
noncomputable def xs := stream 33 cap33 u d (eval% unpackHeights 0x2cb5d950d96bb2a1b2d7654365aeca86cb5d950d96bb2a1b2d7654365aeca86cb5d950d96bb2a1b2d7654365aeca86cb5d950d96bb2a1b2d7654365aeca86cb5d950d76bb2a1b6c71d50d96b8ea86cb5c754365ae3aa1aad75d50d96b8ea86cb1d75435daebaa1aad769435d8ed286ab59d50d23e12ea8681f1a950d03ed32a1947d7a950d03ec41f9d102fe3987ddd5031e41f30f907c83ea819f48f9c7ddd40d7ac7ce3ef206fd83e51fa039e91f790ef947e43dee87fd7)

def K := bookCaps 33 cap33 u d
def C : ℕ → ℕ
  | 2 => 343
  | 3 => 475
  | 4 => 739
  | 5 => 1267
  | 6 => 2323
  | _ => 0

theorem scans_ok : good 33 cap33 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 33)) : Caps p K :=
  bookCaps_caps p valid33 (stream_book scans_ok)
theorem fits : checkWindows K C 33 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q33
