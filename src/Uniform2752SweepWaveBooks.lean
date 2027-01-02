import Lean.ToExpr
import Mathlib.Tactic.Eval
import Uniform2752LargeFirstCheck
import Uniform2752InteriorBandWaveCoverage

/-!
# Certified `Wave.Cyclic.Book` witnesses for `q = 46..73` (`Sweep` `3.1.2.3`)

Computes the 28 `Wave.Cyclic.Book` witnesses directly via `eval%` from `cap46..cap73`,
verified by the single hoisted `decide +kernel` theorem `all_scans_ok`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks
open Wave Wave.Cyclic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

structure BookData where
  q : ℕ
  z : ℕ
  u : ℕ
  d : ℕ
  xs : List (List ℕ × List ℕ)

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n
scoped instance bookDataToExpr : ToExpr BookData where
  toTypeExpr := .const ``BookData []
  toExpr b := mkAppN (.const ``BookData.mk []) #[toExpr b.q, toExpr b.z, toExpr b.u, toExpr b.d, toExpr b.xs]
end FastLit

private def reachW (z t : ℕ) : ℕ := (z >>> (16 * (46 - t))) % 4096

private def rejHeight (q t n r : ℕ) (U : Array ℕ) : ℕ := Id.run do
  let mut bill := 0
  let mut first := 0
  for hi in [0:min 11 (45 - t)] do
    let h := hi + 1
    let pow := 1 <<< h
    let m := min n (min pow (((n + q) * pow + 2048 * r) / 2049))
    if h == 1 then first := m
    bill := 2 * bill + q * m
    let e := U.getD (t + h) 0
    let endB := if h < 11 then e * m else min 2 e * m + (e - 2) * (m - q * first)
    if bill + endB < n * pow then return h
  return 0

private def mkBounds (q z : ℕ) : Array ℕ × Array ℕ := Id.run do
  let mut U := Array.replicate 47 0
  let mut D := Array.replicate 47 0
  U := U.set! 46 q
  let z45 := reachW z 45
  U := U.set! 45 z45
  D := D.set! 45 (z45 + q)
  for ti in [0:44] do
    let t := 44 - ti
    let mut u := 0
    let mut d := q
    let n0 := min 2049 (min (reachW z t) (D.getD (t + 1) 0))
    for ni in [0:n0] do
      let n := n0 - ni
      if n + q ≤ d then break
      let top := min (2049 - n) (n + q)
      if rejHeight q t n top U > 0 then continue
      if n > u then u := n
      let mut lo1 := 0
      let mut hi1 := top + 1
      while lo1 + 1 < hi1 do
        let mid1 := (lo1 + hi1) / 2
        if rejHeight q t n (mid1 - 1) U > 0 then lo1 := mid1 else hi1 := mid1
      let cand := n + q - (hi1 - 1)
      if cand > d then d := cand
    U := U.set! t u
    D := D.set! t d
  return (U, D)

private def packArr (A : Array ℕ) : ℕ := Id.run do
  let mut s := 0
  for t in [1:47] do
    s := s + (A.getD t 0 <<< (16 * (46 - t)))
  return s

private def propose (q t : ℕ) (U : Array ℕ) (high stop d : ℕ) : List ℕ := Id.run do
  let mut out : Array ℕ := #[]
  if high > stop then
    for ai in [0:(high - stop)] do
      let a := high - ai
      let r := min (2049 - a) (a + q - d)
      out := out.push (16 * a + rejHeight q t a r U)
  return out.toList

private def mkBook (q z : ℕ) : BookData :=
  let (U, D) := mkBounds q z
  let rows := (List.range 44).map fun ti =>
    let t := ti + 1
    let n := min 2049 (min (reachW z t) (D.getD (t + 1) 0))
    (propose q t U n (U.getD t 0) 0,
     propose q t U (U.getD t 0) (D.getD t 0 - q) (D.getD t 0 + 1))
  ⟨q, z, packArr U, packArr D, rows⟩

open scoped FastLit in
def books : List BookData := eval%
  ([(46,cap46),(47,cap47),(48,cap48),(49,cap49),(50,cap50),(51,cap51),(52,cap52),
    (53,cap53),(54,cap54),(55,cap55),(56,cap56),(57,cap57),(58,cap58),(59,cap59),
    (60,cap60),(61,cap61),(62,cap62),(63,cap63),(64,cap64),(65,cap65),(66,cap66),
    (67,cap67),(68,cap68),(69,cap69),(70,cap70),(71,cap71),(72,cap72),(73,cap73)]).map
    fun p => mkBook p.1 p.2

def bookOf (q : ℕ) : BookData :=
  books.getD (q - 46) ⟨46, cap46, 0, 0, []⟩

private theorem all_scans_ok :
    books.all (fun b => good b.q b.z b.u b.d b.xs) = true := by
  decide +kernel

theorem book_valid_q (q : ℕ) (hlo : 46 ≤ q) (hhi : q < 74) :
    (bookOf q).q = q ∧ Wave.valid q (bookOf q).z ∧
    Wave.Cyclic.Book q (bookOf q).z (bookOf q).u (bookOf q).d := by
  have hall := List.all_eq_true.mp all_scans_ok
  have hq : q = 46 ∨ q = 47 ∨ q = 48 ∨ q = 49 ∨ q = 50 ∨ q = 51 ∨ q = 52 ∨
      q = 53 ∨ q = 54 ∨ q = 55 ∨ q = 56 ∨ q = 57 ∨ q = 58 ∨ q = 59 ∨
      q = 60 ∨ q = 61 ∨ q = 62 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 66 ∨
      q = 67 ∨ q = 68 ∨ q = 69 ∨ q = 70 ∨ q = 71 ∨ q = 72 ∨ q = 73 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, valid46, witnessed (hall (bookOf 46) (by decide))⟩
  · exact ⟨rfl, valid47, witnessed (hall (bookOf 47) (by decide))⟩
  · exact ⟨rfl, valid48, witnessed (hall (bookOf 48) (by decide))⟩
  · exact ⟨rfl, valid49, witnessed (hall (bookOf 49) (by decide))⟩
  · exact ⟨rfl, valid50, witnessed (hall (bookOf 50) (by decide))⟩
  · exact ⟨rfl, valid51, witnessed (hall (bookOf 51) (by decide))⟩
  · exact ⟨rfl, valid52, witnessed (hall (bookOf 52) (by decide))⟩
  · exact ⟨rfl, valid53, witnessed (hall (bookOf 53) (by decide))⟩
  · exact ⟨rfl, valid54, witnessed (hall (bookOf 54) (by decide))⟩
  · exact ⟨rfl, valid55, witnessed (hall (bookOf 55) (by decide))⟩
  · exact ⟨rfl, valid56, witnessed (hall (bookOf 56) (by decide))⟩
  · exact ⟨rfl, valid57, witnessed (hall (bookOf 57) (by decide))⟩
  · exact ⟨rfl, valid58, witnessed (hall (bookOf 58) (by decide))⟩
  · exact ⟨rfl, valid59, witnessed (hall (bookOf 59) (by decide))⟩
  · exact ⟨rfl, valid60, witnessed (hall (bookOf 60) (by decide))⟩
  · exact ⟨rfl, valid61, witnessed (hall (bookOf 61) (by decide))⟩
  · exact ⟨rfl, valid62, witnessed (hall (bookOf 62) (by decide))⟩
  · exact ⟨rfl, valid63, witnessed (hall (bookOf 63) (by decide))⟩
  · exact ⟨rfl, valid64, witnessed (hall (bookOf 64) (by decide))⟩
  · exact ⟨rfl, valid65, witnessed (hall (bookOf 65) (by decide))⟩
  · exact ⟨rfl, valid66, witnessed (hall (bookOf 66) (by decide))⟩
  · exact ⟨rfl, valid67, witnessed (hall (bookOf 67) (by decide))⟩
  · exact ⟨rfl, valid68, witnessed (hall (bookOf 68) (by decide))⟩
  · exact ⟨rfl, valid69, witnessed (hall (bookOf 69) (by decide))⟩
  · exact ⟨rfl, valid70, witnessed (hall (bookOf 70) (by decide))⟩
  · exact ⟨rfl, valid71, witnessed (hall (bookOf 71) (by decide))⟩
  · exact ⟨rfl, valid72, witnessed (hall (bookOf 72) (by decide))⟩
  · exact ⟨rfl, valid73, witnessed (hall (bookOf 73) (by decide))⟩

#print axioms book_valid_q
end Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks
