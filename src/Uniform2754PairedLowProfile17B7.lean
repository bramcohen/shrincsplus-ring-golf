import Mathlib.Tactic.Eval
import Uniform2754PairedLowCompact

/-! Candidate profiles from PairLite.Bare.run. See PairedLowProfileSeeds2752.md.
The existing profile checks certify the returned tables. -/
namespace Alias29.PairLite.Tape.P1.Compact.ProfileSeeds
set_option autoImplicit false
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

private def seed (d : Nat) (i : Bool) : Nat :=
  let rows := (List.range (d+1)).map fun e =>
    let p := Bare.run 0 0 d e false (2^768) i
    p 0 + (p 1 <<< 256) + (p 2 <<< 512)
  (List.range (3*(d+1))).foldl (fun z j =>
    let a := rows.foldl (fun m row => max m ((row >>> (256*j)) % 2^256)) 0
    z + (a <<< (256*j))) 0

private def seeds : List (Nat × Nat) := eval%
  (List.range 21).map (fun j => (seed (j+8) false, seed (j+8) true))

private def unpack (s : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | n+1, z =>
    let a := z % 2^256
    let p := unpack s n (z >>> 256)
    (a + p.1, a + (p.2 <<< (2*s)))

def entry (b k d : Nat) (i : Bool) : Nat × Nat :=
  let r := seeds.getD (d-8) (0,0)
  let z := (if i then r.2 else r.1) * (15 + 2^768)^k
  let s := stride k d
  let p := unpack s (3*(k+d+1)) z
  let g := FastRows.radix b ^ (k+d+1)
  (2*g*p.1, g*(1+(1 <<< s))*p.2)

end Alias29.PairLite.Tape.P1.Compact.ProfileSeeds

namespace Alias29.PairLite.Tape.P1.Compact.Profile17B7
open FastRows
set_option autoImplicit false

def low : Table := fun k d i => (capital registered 16 7 k d false i, slab registered 16 7 k d false i)
def wide : Table := fun k d i => (capital registered 16 7 k d true i, slab registered 16 7 k d true i)
def high : Table := fun k d i =>
  if k < 6 ∧ 8 ≤ d ∧ k+d ≤ 17 then ProfileSeeds.entry 7 k d i else (0,0)

def data : Data := ⟨low, high, wide⟩

end Alias29.PairLite.Tape.P1.Compact.Profile17B7
