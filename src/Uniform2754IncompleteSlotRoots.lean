import Uniform2754IncompleteSolveCert
/-!
The roots of the slot recursion of the Incomplete suffix at load 28, cuts 32 and 28
(judeallred-f1, CH40b).

`marks` reads the capacity function `capf` at a few points only: `capf 28 t 256` for `t ≤ 45`,
`capf 28 t 1024` for `40 ≤ t ≤ 45` and `capf 28 45 512`.  `capTab` holds those values of
`deep_shapes.cap` (the source's `cap(q, t, w)` at `q = 28`), and `capf_ok` is the hypothesis the
slot theorems take: the capacity function agrees with `capTab` there.  `combos28` lists the
`solve` roots of both cuts grouped by width classes and penalty; each group is certified in its own
module `Uniform2754IncompleteSlotCertNN`.
-/
namespace Uniform2754.IncompleteSlotRoots

open IncompleteSlots IncompleteSolveEval IncompleteSolveCert

/-- The capacity values read by the slots at load 28. -/
def capTab (q t w : ℕ) : ℕ :=
  if q ≠ 28 then 0 else
  match w, t with
  | 256, 39 => 42 | 256, 40 => 38 | 256, 41 => 35 | 256, 42 => 31 | 256, 43 => 28 | 256, 44 => 28
  | 256, 45 => 28
  | 1024, 40 => 98 | 1024, 41 => 84 | 1024, 42 => 70 | 1024, 43 => 56 | 1024, 44 => 42 | 1024, 45 => 28
  | 512, 45 => 28
  | _, _ => 0

/-- A capacity function agrees with `capTab` wherever the slots of cuts 28 and 32 read it. -/
def CapOk (capf : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ t, 39 ≤ t → t ≤ 45 → capf 28 t 256 = capTab 28 t 256)
    ∧ (∀ t, 40 ≤ t → t ≤ 45 → capf 28 t 1024 = capTab 28 t 1024) ∧ capf 28 45 512 = capTab 28 45 512

/-- The `solve` roots of cuts 32 and 28 at load 28, by classes and penalty. -/
def combos28 : List (List Weight × ℕ × List ℕ) := combos (roots capTab 32 28 ++ roots capTab 28 28)

end Uniform2754.IncompleteSlotRoots
