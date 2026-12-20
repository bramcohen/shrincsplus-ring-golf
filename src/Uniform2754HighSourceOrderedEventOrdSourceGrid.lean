import Uniform2754HighSourceOrderedEventOrdSourceCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

def field (x width i : Nat) := (x >>> (width*i)) % 2^width

def mismatch (d k t start words n : Nat) :=
  acc (fun i => if word d k t (start+i) == field words 304 i then 0 else 1) n

def failures (w charges prices n : Nat) :=
  acc (fun i => if valid w (field charges 96 i) (field prices 49 i) then 0 else 1) n

#print axioms failures
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
