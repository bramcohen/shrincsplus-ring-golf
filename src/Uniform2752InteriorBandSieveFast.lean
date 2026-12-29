import Uniform2752InteriorBandSieveUpperRef
import Uniform2752InteriorBandSieveBinsLookup

/-!
A fast evaluator for the main part of the sieve's `H` (`mainH` of
`Uniform2752InteriorBandSieveUpperRef`), in the shape of the Python sieve:

* the profiles are computed once per `(q, r)` (`profilesG`, from gap lists `gl`);
* for `i > 0` one pass per key walks the literal `bins(i)` rows (low decreasing) with the
  entries (gap decreasing), keeping the running maximum of `levels` (`bestRows`);
* each row adds its best vector, scaled by its sparse column counts, into a column-major
  accumulator (`addRow`).

The reference recomputes the profiles for every `(i, j, col)` and the running maximum for
every `low`. Here each `levels` call happens once per `(q, r)`. Equality with `mainH` is a
separate module; this one only defines the evaluator.
-/

namespace Uniform2752InteriorBandSieveFast
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveBinsTab Uniform2752InteriorBandSieveBinsLookup

/-- `profilesFor` with the gap lists `gl`. -/
def profilesG (gl : Nat → Nat → List Nat) (q r : Nat) (caps : List Nat) (m eta' : Nat) : List (Nat × Tail) :=
  if q < m then [] else
  (gl m eta').reverse.filterMap fun g =>
    if m ≤ MAXM ∧ g ≤ MAXG then none
    else
      let c : Int := 4 * g - (caps.getD 0 0 / 4 : Nat) - 4 * eta'
      (small q r m c g).map fun t => (g, t)

/-- The running maximum at each row: rows by decreasing `low`, entries by decreasing gap. -/
def bestRows (i : Nat) :
    List (Nat × Tail) → List Nat → List (Nat × List (Nat × Nat)) → List (List Nat × List (Nat × Nat))
  | _, _, [] => []
  | P, acc, (low, ser) :: R =>
    let taken := P.takeWhile fun e => decide (low ≤ e.1)
    let acc' := taken.foldl (fun a e => vmax a (levels i e.2)) acc
    (acc', ser) :: bestRows i (P.dropWhile fun e => decide (low ≤ e.1)) acc' R

def vadd (a b : List Nat) : List Nat := List.zipWith (· + ·) a b

def addAt : List (List Nat) → Nat → List Nat → List (List Nat)
  | [], _, _ => []
  | v :: vs, 0, w => vadd v w :: vs
  | v :: vs, k + 1, w => v :: addAt vs k w

/-- Add `best` times each column count of a row. -/
def addRow (best : List Nat) (acc : List (List Nat)) (ser : List (Nat × Nat)) : List (List Nat) :=
  ser.foldl (fun a x => addAt a x.1 (best.map (· * x.2))) acc

/-- `partial` for `i`, column-major: `21` columns of `CUT + 1 - min i CUT` values. -/
noncomputable def partialAll (gl : Nat → Nat → List Nat) (q r : Nat) (caps : List Nat) (i : Nat) : List (List Nat) :=
  let n := CUT + 1 - min i CUT
  (binsD i).foldl (fun acc key =>
    let P := profilesG gl q r caps key.1 key.2.1
    if P.isEmpty then acc else
    if i = 0 then key.2.2.foldl (fun a row => addRow (bestZero P row.1 n) a row.2) acc
    else (bestRows i P (List.replicate n 0) key.2.2).foldl (fun a x => addRow x.1 a x.2) acc)
    (List.replicate 21 (List.replicate n 0))

/-- The main part of `H`, row-major: `CUT + 1` rows of `21` columns. -/
noncomputable def mainFast (gl : Nat → Nat → List Nat) (q r : Nat) (caps : List Nat) : List (List Nat) :=
  let parts := (List.range (1 + min q 33)).map fun i => (i, partialAll gl q r caps i)
  (List.range (CUT + 1)).map fun h => (List.range 21).map fun col =>
    (parts.map fun p => if min p.1 CUT ≤ h then
      ceildiv ((p.2.getD col []).getD (h - min p.1 CUT) 0) (FAR * NEAR * T ^ p.1) else 0).sum

/-- Gap lists from a literal table of `(m, eta, gaps ascending)`. -/
def gapOf (tab : List (Nat × Nat × List Nat)) (m eta' : Nat) : List Nat :=
  match tab.find? (fun x => x.1 == m && x.2.1 == eta') with
  | some x => x.2.2
  | none => []

end Uniform2752InteriorBandSieveFast
