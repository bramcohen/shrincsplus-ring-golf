import Uniform2754HighSourceOrderedEventOrdPackExtract

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw

open _root_.Alias29.FastRows

def denominator (b m n : Nat) := radix b * (radix b * 2048^4)^(m+n)

def down (b m n bits counts book L scale j : Nat) :=
  result bits counts book L m n j * scale / denominator b m n

def compress (b m n bits counts book L scale R : Nat) :=
  acc (fun j => down b m n bits counts book L scale j * R^j) 17

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw
