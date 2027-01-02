import Alias29ContactsPairGather
namespace Alias29.PairLite
def get (u b e l : Nat) (i o : Bool) (a : Nat) :=
  matrix u b e l (2^160) (2^1120) (6-e-l) i o a
def trio (p q r : Nat) (a : Nat) := if a=0 then p else if a=1 then q else r
def agrees (u b e l : Nat) (i o : Bool) (f : Nat → Nat) :=
  get u b e l i o 0 = f 0 ∧ get u b e l i o 1 = f 1 ∧ get u b e l i o 2 = f 2
instance (u b e l : Nat) (i o : Bool) (f : Nat → Nat) : Decidable (agrees u b e l i o f) := by
  unfold agrees;infer_instance
def z0 := trio 0x0 0x0 0x0
def pick4 (p00 p01 p10 p11 : Nat → Nat) (i o : Bool) :=
  if i then (if o then p11 else p10) else (if o then p01 else p00)
theorem agrees4 {u b e l : Nat} {p00 p01 p10 p11 : Nat → Nat}
    (h00 : agrees u b e l false false p00 := by decide +kernel)
    (h01 : agrees u b e l false true p01 := by decide +kernel)
    (h10 : agrees u b e l true false p10 := by decide +kernel)
    (h11 : agrees u b e l true true p11 := by decide +kernel)
    (i o : Bool) : agrees u b e l i o (pick4 p00 p01 p10 p11 i o) := by
  cases i <;> cases o <;> assumption
end Alias29.PairLite
