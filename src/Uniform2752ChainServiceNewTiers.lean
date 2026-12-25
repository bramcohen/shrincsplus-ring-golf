import Uniform2753TopScan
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
RISK R5: `pricedRoot` and the `Key`/`Issue` shapes use `Uniform2753.Top` (`tip5, join0..join18, root`, root bits 19, cap 7183).  The 2,752 top on main is `Uniform2752.Top.row` (heap of 823 positions: rows (modulus, child, target) = (524288,7183,1), (256,1492,7183), (128,543,1492), (56,263,543), (32,180,263), (16,144,180), (16,140,144), (1,14,144), (1,13,140), (1,5,14), (1,5,13)): its shapes are NOT the `join_k` of `Uniform2753.Top`, so `pricedRoot` is kept verbatim only as the 2,753 reference and its 2,752 form must be restated over `Uniform2752.Top` once those shapes are `Shp` values.  Numeral dependence: the two rates are `BUDGET_KEYGEN = 395263` and `BUDGET_SIGN = 3744996`, equal on main
(`ShrincsGolf.Parameters`) for the 2,752 profile, and the shapes `tip5, join0 .. join18` are those of
`Uniform2753.Top` (same shapes as `Alias29Fees` `.node 8 7183 t6 t6`, root `19 7183` on main).  If the 2,752 top
shapes equal the 2,753 ones, the 2,753 `rows` lists remain valid unchanged and only need re-checking; otherwise they
must be regenerated.  NOT compiled (no toolchain). -/
namespace Uniform2752.Service.Fee
open Uniform2753.Top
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
#print axioms TierCell.paid
end
end Uniform2752.Service.Fee
