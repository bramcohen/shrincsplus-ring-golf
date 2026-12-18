import Uniform2754OutsideTripleEdgeCounts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def now (r : ℕ) (f : ℕ → ℕ) : ℕ :=
  match r with
  | 0 => f 0
  | x+1 => f (x+1)

theorem nowEq (r : ℕ) (f : ℕ → ℕ) : now r f = f r := by cases r <;> rfl

def scan (h cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,r => if r = 2^h then 1 else 0
  | n+1,l,r => if r < 2^h then
    ((List.range cap).map fun i =>
      let d := 2^(h-i-1)
      let c := ((r+d)/(2*d)) * (2*d)
      if l ≤ c-d then now (min (2^h) (c+d)) (scan h cap n (r+1)) else 0).sum
    else 0

theorem trial : scan 11 8 9 0 0 = 3593 := by decide +kernel
#print axioms trial

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
