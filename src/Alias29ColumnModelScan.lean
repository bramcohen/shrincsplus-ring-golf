import Alias29ColumnRequests
import Alias29SrModelBatch
/- List and node identification specialized from Match.SignerModel. -/
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.Match (Shp disc tauH prs lon eqr lst vls luv sel exl)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open Alias29.Shortage (Ans rsd)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 7000
def shp : Tr → Shp
  | .tip r => .tip r
  | .join b n l r => .join b n (shp l) (shp r)

theorem agree_eq (b : Nat) : agree b = eqr (rsd b) := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp [agree, eqr, rsd]

variable (h : Hash) (c : Ctx)

/-- The functions of the model that a hash gives: below node `(k, i)`, and at it. -/
def orcT : ∀ (t : Tr) (_ _ : Nat), Orc Node Ans (shp t) × (Inp Node (shp t) → Ans)
  | .tip r, k, i => ((), fun n : Fin r => h (c.ask k i n.1 (c.lv k i).1 (c.lv k i).2))
  | .join _ _ l r, k, i => ((orcT l (k - 1) (2 * i), orcT r (k - 1) (2 * i + 1)), fun p : Node × Node => h (c.ask k i 0 p.1 p.2))

theorem cap_shp : ∀ t, (shp t).cap = t.cap
  | .tip _ => rfl
  | .join .. => rfl
theorem E_eq : ∀ (t : Tr) (k i : Nat), E h c t k i = vls merkleNodeOf rsd (shp t) (orcT h c t k i)
  | .tip r, k, i => by
    rw [E, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
  | .join b n l r, k, i => by
    rw [E, E_eq l, E_eq r, dl, agree_eq]; rfl

theorem UV_eq : ∀ (t : Tr) (k i : Nat), UV h c t k i = luv merkleNodeOf rsd (shp t) (orcT h c t k i)
  | .tip r, k, i => by
    rw [UV, E_eq]; rfl
  | .join b n l r, k, i => by
    rw [UV, D, UV_eq l, UV_eq r, E_eq h c l, E_eq h c r, agree_eq]
    rfl


theorem sameNode : merkleNodeOf = Alias29.Shortage.merkleNodeOf := by
  rfl'
theorem inBook (b n : Nat) (l r : Tr) (k i : Nat) (j : Pair)
    (e : j ∈ (D h c b l r k i).take n) :
    j ∈ exl Alias29.Shortage.merkleNodeOf rsd (shp (.join b n l r)) (orcT h c (.join b n l r) k i).1 := by
  apply ShrincsGolfCandidate.Match.lst_sub
  rw [D, E_eq, E_eq, agree_eq,sameNode] at e
  exact e
#print axioms UV_eq
#print axioms inBook
end
end Alias29.Images.FieldTree.Sr.Signer
