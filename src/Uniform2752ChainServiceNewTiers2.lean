import Uniform2752TopTapeScan -- draft in this folder: Shp tree tip5, join0..join18, root over Uniform2752.TopTape
import Uniform2752TopScan -- origin/main: Uniform2752.Top.row
import Alias29SearchSound
set_option autoImplicit false
/-! 2,752 port of `Uniform2754ChainServiceNewTiers`, parametric (generated tables NOT inlined).

Original: three theorems (`base`, `ordinaryLevel`, `pricedRoot`, all generic, no numerals) and two namespaces
`Key` (rate `395263`, `zn = 18447261662779191468`) and `Issue` (rate `3744996`, `zn = 18446798701602677395`) of
about 40 `lev` tables each (`rows0 ... rows13`, checked by `decide +kernel`).  Here:
* the three generic theorems are kept verbatim (namespace renamed);
* `TierCell` / `TierCell.paid` package one table level: the per-level `lev` fact and its caps as data, so that a `Key` or
  `Issue` chain is a list of `TierCell`s whose `rows` come from the generator (see
  `specs/reuse2752-chainnew-numeric.md`) and are never written in a Lean source;
* `TierCell.paid` is `ordinaryLevel` with `C`, `n`, `bits` taken from the cell.
2,752 TOP: `Uniform2752.Top` on main is a heap (`row`, `Draw`, `root_paid`) with NO `Shp` values; the `Shp` tree
`tip5, join0 .. join18, root` over the same rows lives in the draft `Uniform2752TopTapeScan` (namespace `Uniform2752.TopTape`).
`pricedRoot` is stated over that tree; `shape_rows` ties its caps/bit-widths to main's `Uniform2752.Top.row`
(524288/7183, 256/1492/7183, 128/543/1492, 56/263/543, 32/180/263, 16/144/180, 16/140/144), so a change of main's rows breaks
the build instead of silently diverging.  The two rates are `BUDGET_KEYGEN = 395263` and `BUDGET_SIGN = 3744996`
(`ShrincsGolf.Parameters`).  The `Key`/`Issue` `rows0..rows13` must be regenerated for these shapes (they were checked only
against the 2,753 tree, whose `join_k` shapes are identical to the TopTape ones; if that identity is confirmed they stay valid).
NOTE: bits = 6 (modulus 56 level, `join4`..`join5`) has `ne : bits ≠ 6` in `ordinaryLevel`, so those cells need the 56 variant.
NOT compiled (no toolchain). -/
namespace Uniform2752.Service.Fee
open Uniform2752.TopTape
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.SearchCost
open Alias29.Shortage (Node Ans merkleNodeOf rsd bal_rsd)
open Alias29.Signing (rate)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 380

def PaidTable (z : ℝ) (s : Shp) (a : List ℕ) :=
  Tb a ∧ Bd merkleNodeOf label z s a

theorem base (z : ℝ) : PaidTable z tip5 (List.replicate 6 S) := by
  have e (j : ℕ) (hj : j ≤ 5) : (List.replicate 6 S).getD j 0 = S := by
    rw [←List.getElem_eq_getD (h:=by rw [List.length_replicate]; omega), List.getElem_replicate]
  refine ⟨⟨?_,e 0 (by decide)⟩,?_⟩
  · intro i hi
    rw [List.length_replicate] at hi
    rw [e i (by omega),e _ (by omega)]
  · intro j hj
    change j ≤ 5 at hj
    rw [tip5,Mo_tip,e j hj,div_self S_pos.ne']

theorem ordinaryLevel {z : ℝ} {zn : ℕ} (hz : 1 ≤ z) (hn : z*S ≤ zn)
    {l r : Shp} {a b vs : List ℕ} {bits n C : ℕ}
    (x : PaidTable z l a) (y : PaidTable z r b)
    (hl : l.cap = C) (hr : r.cap = C)
    (low : bits ≤ 120) (ne : bits ≠ 6)
    (h : lev zn bits C a b vs = true) (len : n < (full 200 vs).length) :
    PaidTable z (.join bits n l r) (full 200 vs) := by
  obtain ⟨⟨ca,cb⟩,mon,g,f⟩ := full_ok hz hn x.1.1 y.1.1 x.1.2 y.1.2 h
  have e : label bits = rsd bits := by funext v; simp [label,ne]
  have bal : Bal fun v : Ans => label bits (merkleNodeOf v) := by
    rw [e]; exact bal_rsd low
  refine ⟨⟨mon,g⟩,?_⟩
  intro j hj
  change j ≤ n at hj
  exact (join_rhs hz x.1.1 y.1.1 ca cb bits n j l r bal (hl.trans hr.symm)
    hl.le x.2 y.2).trans (f j (hj.trans_lt len))

theorem pricedRoot {z : ℝ} {zn lo out fee : ℕ} (hz : 1 ≤ z) (hn : z*S ≤ zn)
    (lb : (lo:ℝ) ≤ z*S) {A B : List ℕ}
    (x : PaidTable z join7 A) (y : PaidTable z join18 B)
    (test : rt zn 19 7183 A B out = true) (small : fee < 2^16)
    (p : out ≤ pwL lo 16 fee) : Mo merkleNodeOf label z root 1 ≤ z^fee := by
  obtain ⟨⟨ca,cb⟩,h⟩ := rt_ok hz hn x.1 y.1 test
  have bal : Bal fun v : Ans => label 19 (merkleNodeOf v) := by
    have e : label 19 = rsd 19 := by funext v; simp [label]
    rw [e]; exact bal_rsd (by decide)
  refine (join_rhs hz x.1.1 y.1.1 ca cb 19 1 1 join7 join18 bal rfl le_rfl x.2 y.2).trans (h.trans ?_)
  exact (div_le_iff₀ S_pos).mpr ((Nat.cast_le.mpr p).trans (pwL_le (zero_le_one.trans hz) lb 16 fee small))
#print axioms pricedRoot

/-- One certified level of a `Key` / `Issue` chain: the two child shapes have the same cap `C`, the `rows` pass
`lev` against the children's tables `A`, `B`, and the table is long enough for the join size `n`. -/
structure TierCell (zn : ℕ) (l r : Shp) (A B : List ℕ) where
  bits : ℕ
  n : ℕ
  C : ℕ
  rows : List ℕ
  hl : l.cap = C
  hr : r.cap = C
  low : bits ≤ 120
  ne : bits ≠ 6
  ok : lev zn bits C A B rows = true
  len : n < (full 200 rows).length

theorem TierCell.paid {z : ℝ} {zn : ℕ} (hz : 1 ≤ z) (hn : z*S ≤ zn) {l r : Shp} {A B : List ℕ}
    (c : TierCell zn l r A B) (x : PaidTable z l A) (y : PaidTable z r B) :
    PaidTable z (.join c.bits c.n l r) (full 200 c.rows) :=
  ordinaryLevel hz hn x y c.hl c.hr c.low c.ne c.ok c.len

#print axioms base
#print axioms ordinaryLevel
#print axioms pricedRoot

/-- The `Shp` tree has the same targets and child widths as main's heap rows. -/
theorem shape_rows :
    join7.cap = (Uniform2752.Top.row 2).target ∧ join18.cap = (Uniform2752.Top.row 2).target ∧
    join6.cap = (Uniform2752.Top.row 4).target ∧ join5.cap = (Uniform2752.Top.row 8).target ∧
    join4.cap = (Uniform2752.Top.row 16).target ∧ join3.cap = (Uniform2752.Top.row 32).target ∧
    join2.cap = (Uniform2752.Top.row 64).target ∧ join1.cap = (Uniform2752.Top.row 128).target ∧
    (Uniform2752.Top.row 0).child = 7183 ∧ (Uniform2752.Top.row 0).modulus = 2^19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms shape_rows
#print axioms TierCell.paid
end
end Uniform2752.Service.Fee
