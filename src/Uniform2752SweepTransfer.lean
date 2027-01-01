import Uniform2752LargeSweepOuter
import Uniform2752SweepSelectionCert

/-!
# Incoming price transfer checker for Heavy `3.1.2` (`sweepRetained`)

Computes the exact 8-weight linear forms `columns(n)` (`n = 9..19`), rolls the
suffix rectangle (`guard = false` on `[1024, 1536]`, `guard = true` on `[512, 2048]`),
and verifies the per-turn `basic + exits + transfer / 2^23 ≤ P[s]` and guard
`basic + 3*e + transfer_g / 2^23 ≤ g` inequalities in pure `ℕ`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransfer
open Finset Contacts LargePort.Donor
open LargePort.SweepSelection LargePort.SweepSelectionCert
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Weight index `0..7` for `1, 2, 4, 8, 16, 32, 64, 128`. -/
def weightIdx (w : ℕ) : ℕ :=
  match w with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3
  | 16 => 4 | 32 => 5 | 64 => 6 | _ => 7

/-- Compute the 2049-entry array of 8-weight linear forms at lag `n ∈ 9..19`,
matching `Uniform2754WorkerThreeEarlyRates.columns(n)` and `Donor.markerJ`. -/
def columnsAt (n : ℕ) : Array (Array ℕ) :=
  (List.range 10).foldl (fun (arr : Array (Array ℕ)) d0 =>
    let d := d0 + 1
    if n < d + 2 then arr
    else
      let i := n - 2 - d
      if 7 < i then arr
      else
        let L := 1 <<< i
        let jump := 1 <<< d
        let coeff := (2048 >>> d) - 1
        (List.range (L + 1)).foldl (fun arr x =>
          let w := (if x = 0 || x = L then 128 else 256) / L
          let wi := weightIdx w
          let half := jump >>> 1
          let hMod := (x * jump + 2049 - (half % 2049)) % 2049
          (List.range jump).foldl (fun arr off =>
            let z := (hMod + off) % 2049
            let row := arr.getD z (Array.replicate 8 0)
            let row' := row.set! wi (row.getD wi 0 + coeff)
            arr.set! z row') arr) arr)
    (Array.replicate 2049 (Array.replicate 8 0))

/-- Dot product of an 8-entry selection weight vector `A` with an 8-entry form `f`. -/
def dot8 (A f : Array ℕ) : ℕ :=
  (List.range 8).foldl (fun acc i => acc + A.getD i 0 * f.getD i 0) 0

/-- Evaluate `fanout(A, n)` across all 2049 residues for one selection vector `A`. -/
def fanoutVec (cols : Array (Array ℕ)) (A : Array ℕ) : Array ℕ :=
  cols.map (dot8 A)

/-- Direct suffix-rectangle roll step (matching `Uniform2754WorkerThreeEarlyRates.roll`). -/
def rollRows (rows : Array (Array ℕ)) (newVec : Array ℕ) (n low : ℕ) : Array (Array ℕ) :=
  let m := rows.size
  let shiftNeg := (3 <<< (n - 2)) % 2049
  Array.ofFn (n := 2 * m) fun b =>
    let base := (low + 512 * b.val) % 2049
    let left := if b.val < m then (base + 2049 - shiftNeg) % 2049 else base
    let row := rows.getD (b.val % m) #[]
    Array.ofFn (n := row.size) fun j =>
      row.getD j.val 0 + newVec.getD ((left + j.val) % 2049) 0

/-- Exact transfer maximum for turn `s` (`guard = false`: `low = 1024, width = 513`;
`guard = true`: `low = 512, width = 1537`), using precomputed `allCols[0..10]` for `n = 9..19`. -/
def transferMax (allCols : Array (Array (Array ℕ))) (choices : Array (Array ℕ))
    (s : ℕ) (guard : Bool) : ℕ :=
  let low := if guard then 512 else 1024
  let initRows : Array (Array ℕ) :=
    if guard then
      let f9 := fanoutVec (allCols.getD 0 #[]) (choices.getD (s - 9) #[])
      #[Array.ofFn (n := 1537) fun j =>
          let z := 512 + j.val
          max (f9.getD z 0) (f9.getD ((z + 2049 - 384) % 2049) 0)]
    else
      #[Array.replicate 513 0]
  let maxN := min s 19
  let finalRows := (List.range (if maxN < 10 then 0 else maxN - 9)).foldl (fun rows idx =>
    let n := 10 + idx
    let fn := fanoutVec (allCols.getD (n - 9) #[]) (choices.getD (s - n) #[])
    rollRows rows fn n low) initRows
  finalRows.foldl (fun best row => row.foldl max best) 0

/-- Check the basic + exits + transfer inequality at turn `s` (`guard = false`):
`basic(u, q, s) + exits + (x + extra) / 2^23 ≤ P[s]`. -/
def checkTurnPrice (u q e s x Ps : ℕ) (choices : Array (Array ℕ)) : Bool :=
  let n := 2 ^ s
  if u * n ≤ 1024 then
    decide (Ps = 0)
  else
    let hits := (u * n + 2048) / 2049 - n / 2049
    let den := (u - 1) * n
    let bNum := max (q * den) (q * 2048 * hits)
    let x1 := x + (if 10 ≤ s then 4 * (choices.getD (s - 10) #[]).getD 7 0 else 0) +
                  (if 11 ≤ s then (choices.getD (s - 11) #[]).getD 7 0 else 0)
    let exits := (if 11 ≤ s then e else 0) + (if u = 16 && 11 ≤ s && s ≤ 14 then 2 else 0)
    -- bNum / den + exits + x1 / 2^23 ≤ Ps
    decide (bNum * 2^23 + (exits * 2^23 + x1) * den ≤ Ps * 2^23 * den)

/-- Check the guard inequality at `s = 44`:
`basic(u, q, 44) + 3 * e + (x + 10*A35 + 4*A34 + A33) / 2^23 ≤ g`. -/
def checkGuardPrice (u q e x g : ℕ) (choices : Array (Array ℕ)) : Bool :=
  let n := 2 ^ 44
  let hits := (u * n + 2048) / 2049 - n / 2049
  let den := (u - 1) * n
  let bNum := max (q * den) (q * 2048 * hits)
  let x1 := x + 10 * (choices.getD 35 #[]).getD 7 0 +
                 4 * (choices.getD 34 #[]).getD 7 0 +
                     (choices.getD 33 #[]).getD 7 0
  decide (bNum * 2^23 + (3 * e * 2^23 + x1) * den ≤ g * 2^23 * den)

/-- Verify `P[0..45]` and `g` for one `(k, q, e)` triple against `SweepDirected`'s `SweepParams`. -/
def checkTripleTransfer (allCols : Array (Array (Array ℕ))) (tr : TripleCertData)
    (sp : SweepDirected.SweepParams) : Bool :=
  let u := 16 * 2 ^ tr.k
  let choices : Array (Array ℕ) :=
    Array.ofFn (n := 36) fun t => ((tr.early.getD t.val ⟨0, 0, []⟩).A).toArray
  let okTurns := (List.range 46).all fun s =>
    let x := if u * 2^s ≤ 1024 then 0 else transferMax allCols choices s false
    checkTurnPrice u tr.q tr.e s x (tr.P.getD s 0) choices
  let xg := transferMax allCols choices 44 true
  let okGuard := checkGuardPrice u tr.q tr.e xg tr.g choices
  let okBlockP := (List.range 11).all fun b =>
    let mx := max (max (tr.P.getD (4*b) 0) (tr.P.getD (4*b+1) 0))
                  (max (tr.P.getD (4*b+2) 0) (tr.P.getD (4*b+3) 0))
    decide (mx ≤ sp.P.getD b 0)
  let okRho := (List.range 44).all fun s =>
    decide (tr.rho88.getD s 0 ≤ sp.rho.getD s 0)
  let okG := decide (tr.g ≤ sp.guard)
  okTurns && okGuard && okBlockP && okRho && okG

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransfer
