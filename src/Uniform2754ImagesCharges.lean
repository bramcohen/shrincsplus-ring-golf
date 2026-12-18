import Uniform2754ImagesDemand
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases)
def drawsNeeded (b t : ℕ) (l r : List Node) :=
  scan (eqr (rsd b)) l r (l.length+r.length) 0 t

def demands (a : Table) : RowsSpec → ℕ → ℕ → ℕ
  | [],_,t => under w t
  | (b,_)::xs,j,t =>
    let τ := drawsNeeded b t (directList w p x a xs (2*j)) (directList w p x a xs (2*j+1))
    τ + demands a xs (2*j) ((τ+1)/2) + demands a xs (2*j+1) (τ/2)

theorem nodeCharge {s : Shp} (b n : ℕ) (l r : Indexed s) (k t : ℕ) (hk : 2 ≤ k) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (.join b n s s) (k+1) t (l,r) =
      let τ := drawsNeeded b t (vls merkleNodeOf rsd s l) (vls merkleNodeOf rsd s r)
      τ + Weighted.work merkleNodeOf rsd Owner.ftsWeight s k ((τ+1)/2) l.1 +
        Weighted.work merkleNodeOf rsd Owner.ftsWeight s k (τ/2) r.1 := by
  erw [Weighted.work]
  simp only [drawsNeeded,scan_eq,Nat.add_sub_cancel,Owner.ftsWeight,if_neg (Nat.not_lt.mpr hk),one_mul]

variable (h : Draw)
theorem underCharge (o : Fin 64) (b : o.val < w.owners) (e : ¬exception w p x h) (t : ℕ) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (privateShape w) 2 t
      ((leaf p w o (x o).1 (x o).2).get h).1 = under w t := by
  have g := allGood w p x h o b e
  unfold atLeaf at g
  rw [leaf_eq] at g ⊢
  exact costPrivate w _ _ t g
#print axioms nodeCharge
#print axioms underCharge
end
end Uniform2754.Calls.Wire.Opening
