import Uniform2752InteriorBandRates
import Uniform2752InteriorBandLaneRuntime

/-! Explicit transport table for separately checked slots.
See InteriorTransportReuse2752. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport Uniform2752InteriorBandLane
set_option autoImplicit false

abbrev Tables := List (Nat × Nat × Nat) × List (List Nat)

namespace Cache

abbrev Donors := List (List Nat)

def enabled (b f i : Nat) : Bool :=
  if i < b ∧ b-i ≤ 3 ∧ f / 2^(b-i-1) % 2 = 0 then false else true

def source (v : Donors) (s n : Nat) :=
  if s < n then zero10 else v.getD (s-n) zero10

def pick (s n : Nat) (x y : Bool) :=
  if (s-n)/4 = (s-10)/4 then x else y

def four (v : Donors) (s : Nat) (x y : Bool) :=
  (List.range 4).flatMap fun i =>
    sel (if pick s (10+i) x y then source v s (10+i) else zero10)

def triple (I : Inputs) (v : Donors) (s : Nat) :=
  let cost := fun x y => run 6 32 (I.tables false).joint colN (four v s x y)
  (cost true false, cost false true, cost true true)

def six (I : Inputs) (v : Donors) (t : Nat) :=
  (List.range 6).map fun k =>
    delayed (I.tables false).lags k (sel (v.getD t zero10))

def short (T : Tables) (s b f : Nat) :=
  let a := (s-10)/4
  let p := T.1.getD (s-10) (0,0,0)
  if enabled b f a then (if enabled b f (a-1) then p.2.2 else p.1)
  else if enabled b f (a-1) then p.2.1 else 0

def long (T : Tables) (s b f k : Nat) :=
  let t := s-(14+k)
  if s < 14+k ∨ t > 35 then 0
  else if enabled b f (t/4) then (T.2.getD t []).getD k 0 else 0

def charge (T : Tables) (v : Donors) (s b f : Nat) :=
  let u := take v b f (s-10)
  let r := if s < 11 then zero10 else take v b f (s-11)
  u.getD 0 0 + 3*u.getD 1 0 + r.getD 1 0 + short T s b f +
    (List.range 6).foldl (fun x k => x + long T s b f k) 0

end Cache

def bandTables (I : Inputs) (v : List (List Nat)) : Tables :=
  ((List.range 36).map (fun i => Cache.triple I v (10+i)), (List.range 36).map (Cache.six I v))

def siteT (K : Consts) (I : Inputs) (T : Tables) (sel : List (List Nat)) (s block flags : Nat) (terminal : Bool) : Nat :=
  let b := basic I.u I.q s
  if b.1 = 0 then 0
  else
    let v := radd b (((if s ≥ 11 then I.e else 0) + (if 11 ≤ s ∧ s ≤ 14 ∧ I.u = 16 then 2 else 0) +
      (if terminal then 2 * I.e else 0)), 1)
    let v := if I.j + 10 ≤ s ∧ s ≤ I.j + 19 then radd v (I.direct.getD (s - I.j) (0, 1)) else v
    let amount := if terminal = false ∧ 10 ≤ s ∧ s < 46 then Cache.charge T sel s block flags
      else fast (I.tables terminal) terminal
        ((if terminal then (if s < 9 then zero10 else take sel block flags (s-9)) else zero10) ::
          (List.range 10).map fun i => if s < 10+i then zero10 else take sel block flags (s-(10+i)))
    cdiv (K.u * (v.1 * K.alpha + amount * v.2)) (v.2 * K.alpha)

def perT (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (T : Tables) (sel : List (List Nat)) (t : Nat) :
    List (List Nat × (Nat × Nat)) :=
  let block := t / 4
  if t = I.j then List.replicate 8 (zero10, (K.cost, K.unit))
  else
    (List.range 8).map fun flags =>
      let stop := if t < I.j then t + 2 else min 46 (t + 10)
      let v := (List.range (stop - t)).map fun i => siteT K I T sel (t + i) block flags false
      if t < I.j then
        let count := (v.filter (· ≠ 0)).length
        let a := (if count = 2 then [K.alpha / 2, K.alpha / 2] else [0, if count = 0 then 0 else K.alpha]) ++
          List.replicate 8 0
        (a, (cdiv (vmax v * count * K.cost) K.unit, vmax v))
      else if t ≤ 35 then
        let x := v.getD 9 0 :: (List.range 7).map fun i => max (v.getD (8 - i) 0) (v.getD (9 - i) 0)
        let y := ((v.take 2) ++ x).map (max K.u)
        let r := Uniform2752InteriorBandPrice.price P (I.tariffOf (I.cover.getD t 0)) y
        (r.1, (r.2, vmax v))
      else
        (zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) + cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
          vmax v))

def finishT (K : Consts) (I : Inputs) (T : Tables) (sel : List (List Nat)) (charges : List (List (Nat × Nat))) : Rates :=
  let arrivals := [1, 3, 5, 7].map fun f => (List.range 44).map fun s => siteT K I T sel s (s / 4) f false
  let guard := [3, 7].map fun f => cdiv (siteT K I T sel 44 11 f true) K.u
  let block := I.j / 4
  let bound := fun f start stop =>
    cdiv (vmax ((List.range (stop - start)).map fun i => siteT K I T sel (start + i) block f false)) K.u
  let cut := 4 * block + 11
  let stop := I.j + (if I.triple then 3 else 10)
  let front := (List.range 8).map fun f => (bound f (I.j + 1) (min stop cut), bound f cut stop)
  ⟨charges, arrivals, front, guard⟩

end Uniform2752InteriorBandRates
