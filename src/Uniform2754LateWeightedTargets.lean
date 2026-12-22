import Alias29FastRows
import Uniform2754LateExactPrefixQuote

/-! Keep one target per consecutive run of equal words. For each target
the 16 masked counts fit in sixteen 16-bit fields. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
open _root_.Alias29.Alphabet

def threshold (b z m i : Nat) := if m.testBit i then digit z i else _root_.Alias29.FastRows.cap b + 1

def fastBelow (b z m : Nat) :=
  let f := threshold b z m
  _root_.Alias29.FastRows.cnt b (f 0) (f 1) (f 2) (f 3)

structure Target where
  copies : Nat
  wordId : Nat
  packed : Nat

def Target.read (a : Target) (m : Nat) := (a.packed >>> (16*m)) % 65536
def Target.expand (a : Target) := List.replicate a.copies a.wordId

def Target.check (b : Nat) (a : Target) :=
  (List.range 16).all fun m => a.read m == fastBelow b a.wordId m

def checkTable (b : Nat) (l : List Target) :=
  (l.flatMap Target.expand == choices b) && l.all (Target.check b)

def moment (l : List Target) (ms : List Nat) :=
  (l.map fun a => a.copies * (ms.map a.read).prod).sum

def exactMoment (b : Nat) (ms : List Nat) :=
  ((choices b).map fun z => (ms.map (below b z)).prod).sum


end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
