import Uniform2754HighSourceOrderedEventOrdForestGamma

/-! Continue the packed date-41 mass for four further dates by direct
integer recursion. The multiplier 6 leaves room for a terminal potential. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert

namespace Rows
variable (a : Rows)

def flow : Nat → Nat → Nat
  | 0, j => a.M 41 j
  | n+1, j =>
    let t := n+42
    let m := flow n (a.par t j 0) + flow n (a.par t j 1)
    up (a.num t j * (m + a.src t j)) (a.den t j)

def inflow (n j : Nat) :=
  a.flow n (a.par (n+42) j 0) + a.flow n (a.par (n+42) j 1)

def tailOrphan (n j : Nat) :=
  let t := n+42
  up (a.num t j * a.inflow n j * a.partner t * (6*G)) (a.den t j * D^2)

def tailAct (n c : Nat) :=
  let t := n+42
  let j := (1024*c)%2049
  let k := if c == a.X t || c == (a.X t + 2)%2049 then 6*G else 0
  let f := if (c + 4098 - (a.T t + 1023))%2049 < 4 then 6 else 1
  (a.tailOrphan n j + k) * f
end Rows

def tailGamma (h : Bool) (n : Nat) :=
  let a := (rows h).tailAct n
  let b := sweep (fun i => a ((512+i)%2049)) 2048 0
  b.1 + up (a 511 * b.2.2) G

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem tailGamma0 (h : Bool) :
    tailGamma h 0 ≤ 1000000002100 := by cases h <;> decide +kernel
private theorem tailGamma1 (h : Bool) :
    tailGamma h 1 ≤ 1000000002100 := by cases h <;> decide +kernel
private theorem tailGamma2 (h : Bool) :
    tailGamma h 2 ≤ 1000000002100 := by cases h <;> decide +kernel
private theorem tailGamma3 (h : Bool) :
    tailGamma h 3 ≤ 1000000002100 := by cases h <;> decide +kernel

theorem tailGamma_cap (h : Bool) (n : Nat) (hn : n ≤ 3) :
    tailGamma h n ≤ 1000000002100 := by
  match n with
  | 0 => exact tailGamma0 h
  | 1 => exact tailGamma1 h
  | 2 => exact tailGamma2 h
  | 3 => exact tailGamma3 h
  | _+4 => omega

#print axioms tailGamma_cap
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
