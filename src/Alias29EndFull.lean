import FastEndDP2752

/-! Cut 2 replacement for Alias29EndFull: supplies book8, bookOk, previous, result8, resultEq8
via the verified List DP over k+h ≤ 29 without the 173 literal-tree files.
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd

def previous (z i l : Nat) : Int := dpSecond z i l

theorem previousEq (z i l : Nat) : previous z i l = second book8 z i l :=
  dpSecond_eq z i l

def result8 (k h : Nat) : Int := dpFull k h

theorem resultEq8 (k h : Nat) : result8 k h = full book8 k h :=
  dpFull_eq k h

#print axioms resultEq8
#print axioms previousEq
end Alias29.FastEnd
