import Uniform2752Levels
set_option autoImplicit false

/-! UNTESTED port of `Uniform2753Compact`.  The 2,753 file pinned three tree plans (`first`, `middle`, `last`) built from
level tables whose totals are 898520 / 1090041 / 1328199, scarcities 255/247/255 and group counts 511/991/511.  Those are
the 2,753 count tables.  Here a `Compact` is any triple of plans (built with `Levels.tip/full/level` from the 2,752
tables, `lw` and `hlw` as in `Uniform2752Levels`) together with its totals; `totals` is the 2,753 theorem, now over the
plan fields.  No numeral is fixed. -/
namespace Uniform2752.Reuse.Tree.Levels
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Three plans, one per tree, with their leaf totals `n i`. -/
structure Compact (n : Fin 3 → ℕ) where
  plan : ∀ i : Fin 3, Plan i (n i)

/-- The scarcity and group counts of the plans (2,753: `![255,247,255]` and `![511,991,511]`). -/
def Compact.charges {n : Fin 3 → ℕ} (c : Compact n) : Fin 3 → ℕ := fun i => (c.plan i).scarcity
def Compact.groups {n : Fin 3 → ℕ} (c : Compact n) : Fin 3 → ℕ := fun i => (c.plan i).groups

theorem Compact.totals {n : Fin 3 → ℕ} (c : Compact n) (i : Fin 3) :
    Cert i (c.plan i).shape (n i) (c.charges i) (c.groups i) :=
  (c.plan i).cert

#print axioms Uniform2752.Reuse.Tree.Levels.Compact.totals
end
end Uniform2752.Reuse.Tree.Levels
