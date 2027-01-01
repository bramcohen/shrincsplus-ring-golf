import Alias29ContactsPairBare
import Mathlib.Tactic.Eval
namespace PairedLowGen
set_option autoImplicit false

def dig (s x j : Nat) : Nat := (x >>> (s*j)) % (1 <<< s)

def bits (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

def gen (k d : Nat) (i : Bool) (radix : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let s := 365 + 20*(k+d)
  let Y := 1 <<< s
  let rows := (List.range (d+1)).map fun e =>
    (List.range 3).map fun t => Alias29.PairLite.Bare.claim 0 d e false Y i t
  let raised := (List.range 3).map fun t =>
    let p := (List.range (d+1)).foldl
      (fun acc j => acc + ((rows.map fun row => dig s (row.getD t 0) j).foldl max 0 <<< (s*j))) 0
    p * (15+Y)^k
  let v := (List.range (k+d+1)).flatMap fun j => raised.map fun x => dig s x j
  let H := v.foldl Nat.gcd 0
  let w := bits ((v.map fun x => x / H).foldl max 0)
  let mz := v.reverse.foldl
    (fun (m, z) x => (2*m + (if x = 0 then 0 else 1), if x = 0 then z else (z <<< w) + x / H)) (0, 0)
  (s, v.length, H * radix^(k+d+1), w, mz.1, mz.2)

def z (k d : Nat) (i : Bool) : Nat := (gen k d i 1).2.2.2.2.2

end PairedLowGen
