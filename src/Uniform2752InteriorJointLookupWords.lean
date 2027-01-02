import Uniform2752InteriorJointCellFields
import Uniform2752InteriorJointMaskSound

/-! JointLookupWords2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Uniform2752InteriorBandValue
set_option autoImplicit false
abbrev Raw := List (List (List (List Nat)))

def storeOne (s : Nat) (R : Raw) : MaskTab :=
  R.map fun a => a.map fun b => b.map fun z => (encode s (lanes z),weight (lanes z))

def stored (s : Nat) (R : List Raw) := R.map (storeOne s)

def rawRead (R : List Raw) (c h : Nat) (w : Weight) :=
  ((((R.getD w.1 []).getD c []).getD w.2.1 []).getD h [])

private theorem readMap {α β : Type} (f : α → β) (l : List α) (i : Nat) (z : α) :
    (l.map f).getD i (f z) = f (l.getD i z) := by
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem lookupStored (K : Consts) (C : CoreIn) (R : List Raw)
    (c h : Nat) (eq : C.tabs = stored K.field R) :
    LookupWords K C c h (rawRead R c h) := by
  intro w
  rw [eq,stored]
  have get {α β : Type} (f : α → β) (l : List (List α)) (i : Nat) :
      (l.map (List.map f)).getD i [] = (l.getD i []).map f :=
    readMap (List.map f) l i []
  let E := fun z => (encode K.field (lanes z), weight (lanes z))
  change (((((R.map (List.map (List.map (List.map E)))).getD w.1 []).getD c []).getD w.2.1 []).getD h (E [])) = _
  rw [get,get,get,readMap]
  rfl
#print axioms lookupStored

def rawIdeal (K : Consts) (M : MaskIn) (X : Nat → Nat → List Atom) : Raw :=
  (List.range M.k).map fun c => (List.range (size K M)).map fun m =>
    (List.range (exits M c m)).map fun h =>
      let den := M.n * (16 * M.n) ^ (c + m + forced M) * (2 * K.b) ^ m * fact m
      (tab (mass (counts h (X c m)) 15)).map fun t => cdiv (t * M.law) den

theorem idealStored (K : Consts) (M : MaskIn) (X : Nat → Nat → List Atom) :
    ideal K M X = storeOne K.field (rawIdeal K M X) := by
  simp only [ideal,storeOne,rawIdeal,List.map_map,Function.comp_def,price,lanePrice]

#print axioms idealStored
end Uniform2752InteriorBandCore.Exact
