import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q40
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x14a014a014a014a014a014901490148014801480148014801480148014801470147014601450144014401440143014301420141013f013b01370133012e0129012601260121011e011d011a011000fd00e200c2009e007800500028
def d : ℕ := 0x14a014a014a014a014a014a014901490148014801480148014801480148014801470147014601450144014401440143014301420141013f013b01370133012e0129012601260121011e011d011a011000fd00e200c2009e00780000
noncomputable def xs := stream 40 cap40 u d (eval% unpackHeights 0x1958ef481cac79e40e563cf2072b1e7903958f3c81c6c79e40e56cf481c6d9e9039d93d2072b67a40e56cf481cad9e90395b3d2072b67a40e56cf481c6d9e90395b3d2071b67a40e36bd481c6d7a90395af52072b1de90385af3c81c6d79e40e163bbc81c2d79d80df6bcec06eb2776037d93d206f1f0aa40da3e53481b07d5da40da3e441f690368f8e41f7a402fe61f8a3e51f7900c7a07cc3e61f774033ed1f38f947de00d7b87d03e41f9037ed1f30fb8873d23e41f50ef987d43dee87fd7)

def K := bookCaps 40 cap40 u d
def C : ℕ → ℕ
  | 2 => 448
  | 3 => 608
  | 4 => 928
  | 5 => 1568
  | 6 => 2847
  | _ => 0

theorem scans_ok : good 40 cap40 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 40)) : Caps p K :=
  bookCaps_caps p valid40 (stream_book scans_ok)
theorem fits : checkWindows K C 40 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q40
