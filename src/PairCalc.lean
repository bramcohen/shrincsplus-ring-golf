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
/-! `checked` evaluates `value` with `bits` read from 61 packed threshold masks (`calcTab`,
`calcTwelve`) instead of four `pack`s over `words 14` per word; `calcTable` proves the two agree. -/
def calcTab (i : ℕ) : List ℕ :=
  (List.range 20).map fun v => pack (fun t => decide (t.getD i 0 ≤ v)) (words 14)
def calcTwelve : ℕ := pack (fun t => decide (t.getD 2 0 = 0)) (words 14)
def calcBits (h : List ℕ) : Bits :=
  ⟨(calcTab 0).getD (h.getD 0 0) 0, (calcTab 1).getD (h.getD 1 0) 0, (calcTab 2).getD (h.getD 2 0) 0,
   if h.getD 1 0 = 12 then calcTwelve else 0⟩
theorem calcPackFalse (l : List (List ℕ)) : pack (fun _ => false) l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [pack, ih]
theorem calcTabAt (i v : ℕ) (hv : v < 20) :
    (calcTab i).getD v 0 = pack (fun t => decide (t.getD i 0 ≤ v)) (words 14) := by
  simp [calcTab, List.getD_eq_getElem?_getD, hv]
theorem calcBitsEq (h : List ℕ) (h0 : h.getD 0 0 < 20) (h1 : h.getD 1 0 < 20) (h2 : h.getD 2 0 < 20) :
    bits h = calcBits h := by
  unfold bits calcBits
  rw [calcTabAt 0 _ h0, calcTabAt 1 _ h1, calcTabAt 2 _ h2]
  by_cases e : h.getD 1 0 = 12
  · simp only [e, and_true, ↓reduceIte, calcTwelve]
  · simp only [e, and_false, decide_false, ↓reduceIte, calcPackFalse]
theorem calcBounds : ∀ p ∈ wr, p.1.getD 0 0 < 20 ∧ p.1.getD 1 0 < 20 ∧ p.1.getD 2 0 < 20 := by
  decide +kernel
theorem calcTable : table = wr.map fun p => (calcBits p.1, p.2) := by
  unfold table
  apply List.map_congr_left
  intro p hp
  obtain ⟨h0, h1, h2⟩ := calcBounds p hp
  rw [calcBitsEq p.1 h0 h1 h2]
theorem checked : value = 2651667479 := by
  rw [value, calcTable]
  decide +kernel
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
