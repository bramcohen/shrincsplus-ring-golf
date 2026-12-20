import Uniform2754HighSourceOrderedEventOrdPackCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw

open _root_.Alias29.FastRows

def slice (bits word j : Nat) := (word >>> (bits*j)) % (2^bits)

def extract (bits word total j : Nat) :=
  if j < 16 then slice bits word j
  else total - acc (slice bits word) 16

def result (bits counts book L m n j : Nat) :=
  extract bits (grouped counts book L m n (2^bits)) (grouped counts book L m n 1) j

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw
