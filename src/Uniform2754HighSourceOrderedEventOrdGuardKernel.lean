import Alias29ContactsEval
open Short2755.Primary.RootGame.Alias29.FastPairs

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.EndPrice

def terms (q c : Nat) (m a b : Nat) : Int :=
  (m : Int)^c * ((510*b+a : Nat) : Int)^(q-c)

def eightTerms (q c : Nat) (u : Nat → Nat) : Int :=
  terms q c (4*u 0) (2*u 0) 2047 -
  terms q c (2*u 0+u 2) (u 2) 2045 -
  terms q c (2*u 0+(u 8+u 4)) (u 8+u 4) 2045 -
  terms q c (2*u 1) (2*u 0) 2043 +
  terms q c (2*u 0+u 6) (u 6) 2043 +
  terms q c (u 3) (u 2) 2041 +
  terms q c (u 9+u 5) (u 8+u 4) 2041 -
  terms q c (u 7) (u 6) 2039

def runGuard (q c : Nat) : Nat → Int
  | 0 => 0
  | i+1 => runGuard q c i +
      (multiplicity i : Int) * eightTerms q c (cell (aa i) (bb i) (cc i))

def ceiling (table i : Nat) := (table >>> (96*i)) % 2^96

def testGuard (table i : Nat) : Bool :=
    let q := 29 + i / 16
    let c := i % 16
    decide (runGuard q c 165 * 2^96 ≤
      (ceiling table i : Int) * 255 * 1020^c * (510*2048)^(q-c))

def scanGuard (table : Nat) := (List.range 400).all (testGuard table)

theorem scanEntry {table : Nat} (ok : scanGuard table = true) {i : Nat} (hi : i < 400) :
    runGuard (29+i/16) (i%16) 165 * 2^96 ≤
      (ceiling table i : Int) * 255 * 1020^(i%16) * (510*2048)^(29+i/16-i%16) :=
  by
    have ht : testGuard table i = true := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    unfold testGuard at ht
    exact of_decide_eq_true ht

#print axioms scanEntry
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.EndPrice
