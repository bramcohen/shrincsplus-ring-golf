import Uniform2752FinalPProductFullLowDefs

/-!
Statement and proofs; built by the lead before landing.

Statement first. `C1e` scalar continuation (`valT`) and full-degree radius (`rad`) synthesis
via `selDiag`, `buildValTBank`, and `buildRadBankFromValT` for all 33 chosen Product cells.
Produces bit-for-bit identical `valT` and `rad` tables to the replaced literal tables while
eliminating ~3.95 MB of raw hexadecimal literals.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: pure computable definitions only (status (a), zero open inputs).
-/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon

/-- Diagonal-summed selector weight `∑_{i} selPairInt p d_rate N w i (m - i)`. -/
def selDiag (p d_rate N w m : ℕ) : ℕ :=
  Uniform2754.Small.Packed.totalN (fun i =>
    if i ≤ m ∧ m - i ≤ N - w then selPairInt p d_rate N w i (m - i) else 0) (w + 1)

/-- Backward scalar step computing row `b` (`0 ≤ k' ≤ q`) from row `b + 1` (`nextRow`). -/
def stackStepRow (fl : Uniform2754.Small.Packed.Low) (q u b : ℕ) (nextRow : Array ℕ) : Array ℕ :=
  let p := Uniform2754.Small.Packed.num u b
  let d_rate := Uniform2754.Small.Packed.den u b
  Array.ofFn (n := q + 1) fun kpFin =>
    let kp := kpFin.val
    let N := q - kp
    let cmat : Array (Array ℕ) := Array.ofFn (n := N + 1) fun wFin =>
      Array.ofFn (n := N + 1) fun mFin =>
        selDiag p d_rate N wFin.val mFin.val
    let numAcc := (List.range (q + 1)).foldl (fun acc idx =>
      let nt := nextRow.getD idx 0
      if nt == 0 then acc else
      let yCol : Array ℕ := Array.ofFn (n := N + 1) fun mFin =>
        yInt fl u b q kp mFin.val idx
      let pMax := (List.range (N + 1)).foldl (fun best w =>
        let crow := cmat.getD w #[]
        let dotW := (List.range (N + 1)).foldl (fun s m =>
          s + crow.getD m 0 * yCol.getD m 0) 0
        max best dotW) 0
      acc + pMax * nt) 0
    let div := d_rate ^ N * 111 ^ N * yCommonDen u b q kp
    Uniform2754.Small.Packed.ceilDiv numAcc div

/-- Compute all 12 rows `b = 0..11` of `valT` for cell `(q, u)` as an `Array (Array ℕ)`. -/
def stackAllRows (fl : Uniform2754.Small.Packed.Low) (q u : ℕ) : Array (Array ℕ) :=
  let row11 : Array ℕ := Array.ofFn (n := q + 1) fun kpFin =>
    Uniform2754.ChainGuard.seed kpFin.val (q - kpFin.val)
  let rec go (b : ℕ) (nextRow : Array ℕ) (acc : List (Array ℕ)) : List (Array ℕ) :=
    let cur := stackStepRow fl q u b nextRow
    let acc' := cur :: acc
    match b with
    | 0 => acc'
    | b' + 1 => go b' cur acc'
  (go 10 row11 [row11]).toArray

/-- Depth-9 `NatBank` (`512` leaves) storing `valT b k'` at index `b * 32 + k'`. -/
def buildValTBank (fl : Uniform2754.Small.Packed.Low) (q u : ℕ) : NatBank :=
  let rows := stackAllRows fl q u
  NatBank.build (fun idx =>
    let b := idx / 32
    let kp := idx % 32
    if b ≤ 11 ∧ kp ≤ q then (rows.getD b #[]).getD kp 0 else 0) 9 0 1

/-- Depth-12 `NatBank` (`4,096` leaves) storing `rad b k' m` at index `(b * 9 + k') * 32 + m`. -/
def buildRadBankFromValT (fl : Uniform2754.Small.Packed.Low) (vt : NatBank) (q u : ℕ) : NatBank :=
  let V (b kp : ℕ) := vt.get (b * 32 + kp)
  NatBank.build (fun idx =>
    let m := idx % 32
    let jk := idx / 32
    let kp := jk % 9
    let b := jk / 9
    if b < 11 ∧ kp ≤ min 8 q ∧ m ≤ q - kp then
      Uniform2754.Small.Packed.rounded
        (fl (Uniform2754.Small.Packed.shape u b) kp m)
        (V (b + 1)) (kp + m) (fullDenom u b kp m)
    else 0) 12 0 1

/-- Depth-11 `NatBank` (`2,048` leaves) storing `rad b k' m` for `b < 4` (`u = 32` low blocks). -/
def buildRadBankLowFromValT (fl : Uniform2754.Small.Packed.Low) (vt : NatBank) (q u : ℕ) : NatBank :=
  let V (b kp : ℕ) := vt.get (b * 32 + kp)
  NatBank.build (fun idx =>
    let m := idx % 32
    let jk := idx / 32
    let kp := jk % 9
    let b := jk / 9
    if b < 4 ∧ kp ≤ min 8 q ∧ m ≤ q - kp then
      Uniform2754.Small.Packed.rounded
        (fl (Uniform2754.Small.Packed.shape u b) kp m)
        (V (b + 1)) (kp + m) (fullDenom u b kp m)
    else 0) 11 0 1

#print axioms selDiag
#print axioms buildValTBank
#print axioms buildRadBankFromValT
#print axioms buildRadBankLowFromValT
end Uniform2754.ChainDetailed.Product
