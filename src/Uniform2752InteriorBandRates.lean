import Uniform2752InteriorBandPrice
import Uniform2752InteriorBandTransport

/-!
The directional site prices of one band, as `rates(u, q, e, j, triple)` in
docs/reduction/scripts/Uniform2754WorkerThreeInteriorPrices.py computes them.

The inputs that Fold reads from scans are parameters: the allowances by lag
(`EarlyArcs.allowances(triple)`, rationals as numerator and denominator), the
coverage by slot (`EarlyWave.coverage(q)`), the tariff of each coverage, and
the transport tables. `basic` and `complete` are the closed forms of
`EarlyRates.basic` and `EarlyPrices.complete`.

Rationals are pairs `(numerator, denominator)` with a positive denominator; only
their ceilings and comparisons are used, so they are never reduced.
-/

namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandPrice Uniform2752InteriorBandTransport

def cdiv (n d : Nat) : Nat := (n + d - 1) / d

abbrev Rat := Nat × Nat

def radd (a b : Rat) : Rat := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- `EarlyRates.basic(u, q, s)`. -/
def basic (u q s : Nat) : Rat :=
  let n := 2 ^ s
  if u * n ≤ 1024 then (0, 1)
  else
    let hits := (u * n + 2048) / 2049 - n / 2049
    if q * ((u - 1) * n) ≥ q * 2048 * hits then (q, 1) else (q * 2048 * hits, (u - 1) * n)

/-- `EarlyPrices.complete(height, r)`: `p = r / 65536`, then `height` times
`v ← p² + 2pv + v²/p` from `v = 0` (or `v = p` at height one), times `2^88`,
rounded up. With `p = r/D` and `v = a/b` the step is
`(r² b² + 2 r a b D + a² D²) / (D² b²)` over `p`, kept as one fraction. -/
def complete (cost unit height r : Nat) : Nat :=
  if height = 1 then cdiv (cost * r) unit
  else
    let v := (List.range height).foldl
      (fun (v : Rat) _ =>
        -- p² + 2 p v + v² / p with p = r / unit, v = a / b
        let a := v.1
        let b := v.2
        (r * r * r * b * b + 2 * r * r * a * b * unit + a * a * unit * unit * unit,
          unit * unit * r * b * b))
      (0, 1)
    cdiv (cost * v.1) v.2

/-- Fold's constants. -/
structure Consts where
  u : Nat := 32
  unit : Nat := 65536
  cost : Nat := 2 ^ 88
  alpha : Nat := 2 ^ 25

/-- One band and its inputs. -/
structure Inputs where
  u : Nat
  q : Nat
  e : Nat
  j : Nat
  triple : Bool
  /-- `allowances(triple)[n]` for lags `n < 20`. -/
  direct : List Rat
  /-- `coverage(q)[t]` for slots `t ≤ 35`. -/
  cover : List Nat
  /-- The tariff of load `q` at a coverage. -/
  tariffOf : Nat → Tariff
  /-- Transport tables without and with the guard. -/
  tables : Bool → Fast

def zero10 : List Nat := List.replicate 10 0

def vmax (xs : List Nat) : Nat := xs.foldl max 0

def zmax : List (List Nat) → List Nat
  | [] => zero10
  | v :: vs => (vs.foldl (fun acc w => (acc.zip w).map fun p => max p.1 p.2) v)

/-- `take(t)` of `site`: the selection vector of slot `t`, or zero outside
slots `0..35` or for a near block whose flag is off. -/
def take (sel : List (List Nat)) (block flags t : Nat) : List Nat :=
  if t > 35 then zero10
  else
    let lag := block - t / 4
    if t / 4 < block ∧ lag ≤ 3 ∧ flags / 2 ^ (lag - 1) % 2 = 0 then zero10 else sel.getD t zero10

/-- `site(s, block, flags, terminal)`. -/
def site (K : Consts) (I : Inputs) (sel : List (List Nat)) (s block flags : Nat) (terminal : Bool) : Nat :=
  let b := basic I.u I.q s
  if b.1 = 0 then 0
  else
    let v := radd b (((if s ≥ 11 then I.e else 0) + (if 11 ≤ s ∧ s ≤ 14 ∧ I.u = 16 then 2 else 0) +
      (if terminal then 2 * I.e else 0)), 1)
    let v := if I.j + 10 ≤ s ∧ s ≤ I.j + 19 then radd v (I.direct.getD (s - I.j) (0, 1)) else v
    let lagRow := fun n => if s < n then zero10 else take sel block flags (s - n)
    let rows := (if terminal then lagRow 9 else zero10) :: (List.range 10).map fun i => lagRow (10 + i)
    let T := fast (I.tables terminal) terminal rows
    cdiv (K.u * (v.1 * K.alpha + T * v.2)) (v.2 * K.alpha)

/-- Slot `t` given the selection vectors of the slots before it: for each of
the eight flags, the selection vector of the slot and its charge (fee and
maximum). At `t = j` the vectors are zero and the charges `(cost, unit)`. -/
def per (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (sel : List (List Nat)) (t : Nat) :
    List (List Nat × (Nat × Nat)) :=
  let block := t / 4
  if t = I.j then List.replicate 8 (zero10, (K.cost, K.unit))
  else
    (List.range 8).map fun flags =>
      let stop := if t < I.j then t + 2 else min 46 (t + 10)
      let v := (List.range (stop - t)).map fun i => site K I sel (t + i) block flags false
      if t < I.j then
        let count := (v.filter (· ≠ 0)).length
        let a := (if count = 2 then [K.alpha / 2, K.alpha / 2] else [0, if count = 0 then 0 else K.alpha]) ++
          List.replicate 8 0
        (a, (cdiv (vmax v * count * K.cost) K.unit, vmax v))
      else if t ≤ 35 then
        let x := v.getD 9 0 :: (List.range 7).map fun i => max (v.getD (8 - i) 0) (v.getD (9 - i) 0)
        let y := ((v.take 2) ++ x).map (max K.u)
        let r := price P (I.tariffOf (I.cover.getD t 0)) y
        (r.1, (r.2, vmax v))
      else
        (zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) + cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
          vmax v))

/-- The selection vectors so far (slots up to 35) and the charges. -/
structure State where
  sel : List (List Nat)
  charges : List (List (Nat × Nat))

def step (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (S : State) (t : Nat) : State :=
  let p := per K P I S.sel t
  ⟨if t ≤ 35 then S.sel ++ [zmax (p.map (·.1))] else S.sel, S.charges ++ [p.map (·.2)]⟩

/-- The prices of a band, as Fold's `Prices`: slots (44 × 8 of fee and
maximum), arrivals (flags 1, 3, 5, 7 × 44 sites), the eight fronts (early,
late) and the two guard rates (flags 3, 7). -/
structure Rates where
  slots : List (List (Nat × Nat))
  arrivals : List (List Nat)
  front : List (Nat × Nat)
  guard : List Nat

/-- The prices from the selection vectors and the charges. -/
def finish (K : Consts) (I : Inputs) (sel : List (List Nat)) (charges : List (List (Nat × Nat))) : Rates :=
  let arrivals := [1, 3, 5, 7].map fun f => (List.range 44).map fun s => site K I sel s (s / 4) f false
  let guard := [3, 7].map fun f => cdiv (site K I sel 44 11 f true) K.u
  let block := I.j / 4
  let bound := fun f start stop =>
    cdiv (vmax ((List.range (stop - start)).map fun i => site K I sel (start + i) block f false)) K.u
  let cut := 4 * block + 11
  let stop := I.j + (if I.triple then 3 else 10)
  let front := (List.range 8).map fun f => (bound f (I.j + 1) (min stop cut), bound f cut stop)
  ⟨charges, arrivals, front, guard⟩

def rates (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) : Rates :=
  let S := (List.range 44).foldl (step K P I) ⟨[], []⟩
  finish K I S.sel S.charges

/-- A list of selection vectors is a certificate when slot `t`, run on the
vectors before it, gives vector `t` back. -/
def Cert (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (sel : List (List Nat)) : Prop :=
  sel.length = 36 ∧ ∀ t < 36, sel.getD t zero10 = zmax ((per K P I (sel.take t) t).map (·.1))

theorem fold_state (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) {sel : List (List Nat)}
    (h : Cert K P I sel) : ∀ n ≤ 44,
      (List.range n).foldl (step K P I) ⟨[], []⟩ =
        ⟨sel.take n, (List.range n).map fun t => (per K P I (sel.take t) t).map (·.2)⟩
  | 0, _ => rfl
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, fold_state K P I h n (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, step, List.map_append, List.map_cons, List.map_nil]
    congr 1
    by_cases hn36 : n ≤ 35
    · rw [if_pos hn36, ← h.2 n (by omega)]
      have hl : n < sel.length := by rw [h.1]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hl]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    · rw [if_neg hn36]
      rw [List.take_of_length_le (by rw [h.1]; omega), List.take_of_length_le (by rw [h.1]; omega)]

/-- With a certificate, the prices are `finish` of it: each slot is checked
alone, and the prices need no fold. -/
theorem rates_of_cert {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {sel : List (List Nat)} (h : Cert K P I sel) :
    rates K P I = finish K I sel ((List.range 44).map fun t => (per K P I (sel.take t) t).map (·.2)) := by
  unfold rates
  simp only []
  rw [fold_state K P I h 44 (Nat.le_refl _), List.take_of_length_le (by rw [h.1]; omega)]

end Uniform2752InteriorBandRates
