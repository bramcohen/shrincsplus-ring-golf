import RootGuardCertOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
def pack (f : List ℕ → Bool) : List (List ℕ) → ℕ
| [] => 0
| t::ts => (f t).toNat + 512 * pack f ts
structure Bits where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def bits (h : List ℕ) : Bits :=
  ⟨pack (fun t => decide (t.getD 0 0 ≤ h.getD 0 0)) (words 14),
   pack (fun t => decide (t.getD 1 0 ≤ h.getD 1 0)) (words 14),
   pack (fun t => decide (t.getD 2 0 ≤ h.getD 2 0)) (words 14),
   pack (fun t => decide (t.getD 2 0 = 0 ∧ h.getD 1 0 = 12)) (words 14)⟩
def score (x y : Bits) : ℕ :=
  let a := x.a ||| y.a
  let b := x.b ||| y.b
  let c := x.c ||| y.c
  let d := x.d ||| y.d
  let one := (a &&& b &&& c) % 511 + (a &&& d) % 511
  let two := (a &&& (x.c ||| y.d)) % 511 + (a &&& (y.c ||| x.d)) % 511
  let far := (x.b &&& x.c) % 511 + x.d % 511 + (y.b &&& y.c) % 511 + y.d % 511
  one^2 + two^2 + 2*far^2
def table := wr.map fun p => (bits p.1,p.2)
def value := (table.map fun p => p.2 * (table.map fun q => q.2 * score p.1 q.1).sum).sum
theorem checked : value = 2651667479 := by decide +kernel
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
