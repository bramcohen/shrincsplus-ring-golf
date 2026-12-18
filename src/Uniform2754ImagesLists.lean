import Uniform2754ImagesSameRoot
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases)

def readUpper (t : Table) (c : Channel) (y : Pair) :=
  t ⟨upper p c y.1.toFin y.2.toFin,upper_bound ..⟩
def combine (b n : ℕ) (l r : List Node) :=
  (disc (eqr (rsd b)) l r (l.length + r.length)).take n

def directList (t : Table) : RowsSpec → ℕ → List Node
  | [], j => let o := Fin.ofNat 64 j
             labels (actualRoot t w (widen p) o (x o))
  | (b,n)::xs,j =>
    let a := directList t xs (2*j)
    let c := directList t xs (2*j+1)
    let k := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    (combine b n a c).map fun y => merkleNodeOf (readUpper p t k y)

def directOffers (t : Table) :=
  combine 7 722181 (directList w p x t (levels w) 0) (directList w p x t (levels w) 1)

variable (h : Draw)
theorem privateList (o : Fin 64) (b : o.val < w.owners) (e : ¬exception w p x h) :
    vls merkleNodeOf rsd (privateShape w) ((leaf p w o (x o).1 (x o).2).get h) =
      labels (actualRoot (packets h) w (widen p) o (x o)) := by
  have a := allGood w p x h o b e
  unfold atLeaf at a
  rw [leaf_eq] at a ⊢
  rw [owner_values w _ _ a]
  exact congrArg labels (funext fun k => (matchesEntry w o k p x h e b).symm)

theorem mergeRead (j k : ℕ) (hj : j < 32) (hk : k < 5) :
    readUpper p (packets h) (.merge (Fin.ofNat 5 k) (Fin.ofNat 32 j)) =
      (channel p (.merge ⟨k,hk⟩ ⟨j,hj⟩)).get h := by
  have a : Fin.ofNat 5 k = ⟨k,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  have b : Fin.ofNat 32 j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
  rw [a,b]
  rfl
#print axioms privateList
#print axioms mergeRead
end
end Uniform2754.Calls.Wire.Opening
