import Alias29FastRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw

open _root_.Alias29.FastRows

def slot (labels L i : Nat) := ((labels >>> (10*i)) % 1024) % L

def census (labels L N : Nat) :=
  acc (fun i => 4096^(slot labels L i)) N

def copies (counts j : Nat) := (counts >>> (12*j)) % 4096

def field (book j k : Nat) := (book >>> (56*(4*j+k))) % (2^56)

def term (book j m n B : Nat) :=
  (field book j 0 + field book j 1 * B)^m * (field book j 2 + field book j 3 * B)^n

def grouped (counts book L m n B : Nat) :=
  acc (fun j => copies counts j * term book j m n B) L

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw
