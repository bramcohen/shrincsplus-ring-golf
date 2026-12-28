import LateDirectSpanRun

namespace Uniform2754.LateProduct.Fast.Bank.Run.Span

structure Levels where
  offsets : Nat → Nat
  values : Nat → Nat

def expand (code : Nat) :=
  let q := code >>> 15
  if q < 2 then code else (32768 + (code &&& 32767)) <<< (q-1)

def Levels.read (T : Levels) (p d a r : Nat) :=
  let j := get T.offsets 15 (18*(p-32)+d)
  min (2^224-1) (expand (get T.values 23 (j+tri (a+r)+a)))

end Uniform2754.LateProduct.Fast.Bank.Run.Span
