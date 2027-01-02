import Lean.ToExpr
import Mathlib.Tactic.Eval
import Uniform2752SweepSelectionCert
import Uniform2752SweepDirected

/-!
# Computable `TripleCertData` builder from packed `(P, g)` bytes

Reconstructs every `EarlyRootData` (`rIdx, h, A`) and every 88-bit `rho88`
deterministically from `(k, q, e)` and the 47-byte packed `(P[0..45], g)` word,
reducing `Uniform2752SweepDonorCert{16,32,64}` from 2.43 MB to ~15 KB raw
while keeping every `decide +kernel` check and public theorem type unchanged.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelection
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert
open Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks
open Short2755.Primary.RootGame.Alias29.Contacts.Wave
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n

scoped instance earlyRootToExpr : ToExpr EarlyRootData where
  toTypeExpr := .const ``EarlyRootData []
  toExpr e := mkAppN (.const ``EarlyRootData.mk []) #[toExpr e.rIdx, toExpr e.h, toExpr e.A]

scoped instance tripleCertToExpr : ToExpr TripleCertData where
  toTypeExpr := .const ``TripleCertData []
  toExpr t := mkAppN (.const ``TripleCertData.mk [])
    #[toExpr t.k, toExpr t.q, toExpr t.d, toExpr t.e, toExpr t.P, toExpr t.g, toExpr t.rho88, toExpr t.early]

scoped instance sweepParamsToExpr : ToExpr SweepDirected.SweepParams where
  toTypeExpr := .const ``SweepDirected.SweepParams []
  toExpr sp := mkAppN (.const ``SweepDirected.SweepParams.mk []) #[toExpr sp.P, toExpr sp.rho, toExpr sp.guard]
end FastLit

def ceildiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Exact 24-bit top-down binary search for the smallest `h` with `h ^ k * b ≥ a`
(exact whenever `h < 2^24`; all 22,464 sweep early roots satisfy `h ≤ 0x694487 < 2^23`). -/
def upperRoot24 (a b k : ℕ) : ℕ :=
  if a = 0 then 0
  else
    let h := (List.range 24).foldl (fun acc j =>
      let cand := acc + 2 ^ (23 - j)
      if cand ^ k * b < a then cand else acc) 0
    h + 1

def findRatioIdx (r d : ℕ) : ℕ :=
  (ratioTable.findIdx? fun e => e.r == r && e.d == d).getD 0

def buildEarlyRoot (c d rMax : ℕ) : EarlyRootData × ℕ :=
  let rIdx := findRatioIdx rMax d
  let rd := ratioTable.getD rIdx ⟨0, 2, 0, [], [], []⟩
  if c = 0 then
    (⟨rIdx, 0, [0, 0, 0, 0, 0, 0, 0, 0]⟩, 2 ^ 88)
  else
    let single := rd.r * 2048 ^ (d - 1) * c ^ d
    let total := rd.M + 5 * single
    let denom := (2048 * c) ^ d
    if denom ≤ total then
      (⟨rIdx, 0, [0, 0, 0, 0, 0, 0, 0, 0]⟩, 2 ^ 88)
    else
      let h := (List.range d).foldl (fun acc k0 =>
        let k := k0 + 1
        let a := rd.rNum.getD k0 0 * (2 ^ 23 * rd.M) ^ k
        let b := rd.rDen.getD k0 1 * total
        if acc ^ k * b < a then upperRoot24 a b k else acc) 0
      let A := (rd.one.map fun v => ceildiv (h * v) rd.M) ++ [ceildiv (2 ^ 23 * single) total]
      let rho88 := ceildiv (total * 2 ^ 88) denom
      (⟨rIdx, h, A⟩, rho88)

def buildLateRho88 (t : ℕ) (P : List ℕ) : ℕ :=
  let rMax := (List.range (44 - t)).foldl (fun m j => max m (P.getD (t + 2 + j) 0)) 0
  let tail :=
    if t = 43 then (rMax * 2 ^ 88 + 2047) / 2048
    else Uniform2752InteriorBandRates.complete (2 ^ 88) 2048 (44 - t) rMax
  ceildiv ((P.getD t 0 + P.getD (t + 1) 0) * 2 ^ 88 + tail * 2048) 2048

def buildTripleCert (k q e packed : ℕ) : TripleCertData :=
  let deg := if q ≤ 51 then 4 else if q ≤ 60 then 3 else 2
  let P := (List.range 46).map fun s => (packed >>> (8 * s)) &&& 255
  let g := (packed >>> (8 * 46)) &&& 255
  let bd := bookOf q
  let cov := coverage q bd.z bd.u bd.d
  let earlyPairs := (List.range 36).map fun t =>
    let rMax := (List.range 10).foldl (fun m j => max m (P.getD (t + j) 0)) 0
    buildEarlyRoot (cov.getD t 0) deg rMax
  let early := earlyPairs.map Prod.fst
  let earlyRho := earlyPairs.map Prod.snd
  let lateRho := (List.range 8).map fun i => buildLateRho88 (36 + i) P
  ⟨k, q, deg, e, P, g, earlyRho ++ lateRho, early⟩

def buildAllCerts (k q0 nRows : ℕ) (packedList : List ℕ) : List (List TripleCertData) :=
  (List.range nRows).map fun r =>
    (List.range 8).map fun j =>
      let e := [1, 2, 3, 5, 8, 13, 20, 29].getD j 1
      buildTripleCert k (q0 + r) e (packedList.getD (8 * r + j) 0)

def paramsOfCert (tr : TripleCertData) : SweepDirected.SweepParams :=
  let Pblk := (List.range 11).map fun b =>
    max (max (tr.P.getD (4 * b) 0) (tr.P.getD (4 * b + 1) 0))
        (max (tr.P.getD (4 * b + 2) 0) (tr.P.getD (4 * b + 3) 0))
  ⟨Pblk, tr.rho88, tr.g⟩

def buildAllParams (k q0 nRows : ℕ) (packedList : List ℕ) : List (List SweepDirected.SweepParams) :=
  (buildAllCerts k q0 nRows packedList).map (·.map paramsOfCert)

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen
