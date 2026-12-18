import Uniform2754OrdinaryHistoryProbeTreeJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


namespace Seam.Tree

inductive Leaves where
  | leaf (s : Bool)
  | node (x y : Leaves)
  deriving DecidableEq

def wire : Leaves → Wire
  | .leaf s => (s,0,0)
  | .node x y => glue (wire x) (wire y)
def blocked : Leaves → ℕ
  | .leaf _ => 0
  | .node x y => blocked x + blocked y + overlap (wire x) (wire y)
def count : Leaves → ℕ
  | .leaf s => s.toNat
  | .node x y => count x + count y
def unit (x : Leaves) : Action :=
  single (wire x) (blocked x) ((-1:ℚ)^count x)
def aggregate (X : Finset Leaves) : Action := fun k f => ∑ x ∈ X,unit x k f
def pair (x : Leaves × Leaves) := Leaves.node x.1 x.2

theorem unitJoin (x y : Leaves) : unit (.node x y) = join (unit x) (unit y) := by
  rw [unit,unit,unit,oneJoin,wire,blocked,count,pow_add]

theorem aggregateJoin (X Y : Finset Leaves) :
    aggregate ((X ×ˢ Y).image pair) = join (aggregate X) (aggregate Y) := by
  funext k f
  rw [aggregate,sum_image,sum_product]
  · simp only [pair,unitJoin,join,aggregate]
    conv => lhs;arg 2;ext x;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro ij _
    conv => lhs;arg 2;ext x;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro ab _
    apply sum_congr rfl
    intro x _
    simp only [unit,single,mul_sum]
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
  simp [pair] at h
  exact Prod.ext h.1 h.2
#print axioms aggregateJoin
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
