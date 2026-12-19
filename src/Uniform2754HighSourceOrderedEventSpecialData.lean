import Uniform2754HighSourceOrderedEventSpecialTab
/-!
Literal table rows and the per-date check (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

A row of the table (date `t`) is a pair of binary trees of depth 12 (4096 leaves, sites `d < 2049` used), for orientation `e = false, true`;
`Tr.get 12 tree d` is the lookup (12 steps).  `dateOK D P aN bN GamN t nx cur` is the `TabOK` conjuncts for ONE date `t`
(`cur` = row of date `t`, `nx` = row of date `t + 1`), as a decidable statement over `d < 2049` and the two orientations and next bits.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

inductive Tr : Type
  | leaf : ℕ → Tr
  | node : Tr → Tr → Tr

def Tr.get : ℕ → Tr → ℕ → ℕ
  | 0, Tr.leaf v, _ => v
  | 0, Tr.node _ _, _ => 0
  | _ + 1, Tr.leaf _, _ => 0
  | k + 1, Tr.node l r, i => if i < 2 ^ k then Tr.get k l i else Tr.get k r (i - 2 ^ k)

/-- A row: the trees for `e = false` and `e = true`, read as a table `ℕ → Bool → ℕ`. -/
def rowFn (R : Tr × Tr) (d : ℕ) (e : Bool) : ℕ := Tr.get 12 (if e then R.2 else R.1) d

/-- The `TabOK` conjuncts at one date (with scale `D`, rate bound `P`, constants `a`, `b`, root factor `G`). -/
def dateOK (D P a b G t : ℕ) (nx cur : ℕ → Bool → ℕ) : Prop :=
  (∀ d, d < 2049 → ∀ e c : Bool, kS' D P nx d c ≤ D ^ 3 * (cur d e + D)) ∧
  (1 ≤ t → ∀ e : Bool, D + a ≤ cur (epsv e) e) ∧
  (1 ≤ t → ∀ d, d < 2049 → ∀ e c : Bool,
    (d = (epsv e + 1025) % 2049 ∨ d = (epsv e + 1024) % 2049) →
      (D + b) * kS' D P nx d c ≤ D ^ 4 * cur d e) ∧
  (∀ e c : Bool, kS' D P nx (epsv e) c ≤ G)

instance dateOK_dec (D P a b G t : ℕ) (nx cur : ℕ → Bool → ℕ) : Decidable (dateOK D P a b G t nx cur) := by
  unfold dateOK; infer_instance

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
