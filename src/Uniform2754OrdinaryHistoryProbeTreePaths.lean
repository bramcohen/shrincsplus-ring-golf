import Uniform2754OrdinaryHistoryProbeTreeAggregate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

def all : ℕ → Finset Leaves
  | 0 => {.leaf false,.leaf true}
  | n+1 => ((all n) ×ˢ (all n)).image pair

def run : ℕ → Action
  | 0 => fun k f => if k=0 then f (false,0,0) - f (true,0,0) else 0
  | n+1 => join (run n) (run n)

theorem runEq (n : ℕ) : run n = aggregate (all n) := by
  induction n with
  | zero =>
    funext k f
    cases k with
    | zero => simp [run,all,aggregate,unit,single,wire,count,sub_eq_add_neg]
    | succ k => simp [run,all,aggregate,unit,single,blocked]
  | succ n ih => rw [run,all,aggregateJoin,ih]

def branch (b : Bool) : List Bool ↪ List Bool where
  toFun := List.cons b
  inj' := by intro x y h; exact (List.cons.inj h).2

@[simp] theorem branchApply (b : Bool) (xs : List Bool) : branch b xs = b::xs := rfl

def extend (X Y : Finset (List Bool)) := X.map (branch false) ∪ Y.map (branch true)
theorem memExtend (b : Bool) (xs : List Bool) (X Y : Finset (List Bool)) :
    b::xs ∈ extend X Y ↔ if b then xs ∈ Y else xs ∈ X := by
  cases b <;> simp [extend]

theorem distinct (X Y : Finset (List Bool)) :
    Disjoint (X.map (branch false)) (Y.map (branch true)) := by
  rw [disjoint_left]
  rintro _ h g
  obtain ⟨x,_,rfl⟩ := mem_map.mp h
  obtain ⟨y,_,h⟩ := mem_map.mp g
  simp at h

def paths : Leaves → Finset (List Bool)
  | .leaf s => if s then {[]} else ∅
  | .node x y => extend (paths x) (paths y)

theorem pathCount (x : Leaves) : (paths x).card = count x := by
  induction x with
  | leaf s => cases s <;> simp [paths,count]
  | node x y i j => rw [paths,extend,card_union_of_disjoint (distinct _ _),card_map,card_map,i,j,count]
#print axioms runEq
#print axioms pathCount
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
