import Uniform2754HighSourceOrderedEventOrdPackCode
import Uniform2754HighSourceOrderedEventOrdPackWalk

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw

open _root_.Alias29.FastRows

def marked (s d : Nat) : Bool := (s >>> d) % 2 == 1
def entry (h d : Nat) : Nat := if d < h then 0 else 1
def rest (h p s d : Nat) : Nat :=
  2048 - entry h d * (if marked s d = true ∧ p ≠ d then 3 else 1)

def value (b h p s i z : Nat) (c : Bool) :=
  walk b i (marked s) (rest h p s) (entry h) z 4 (fun _ => false) c

def matchesAt (b h p s labels L book i : Nat) : Bool :=
  let j := slot labels L i
  let x := value b h p s i 0 true
  let u := value b h p s i 0 false
  field book j 0 == x &&
  field book j 1 == value b h p s i 1 true - x &&
  field book j 2 == u &&
  field book j 3 == value b h p s i 1 false - u

def defects (b h p s labels L book : Nat) :=
  acc (fun i => if matchesAt b h p s labels L book i then 0 else 1) (radix b)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw
