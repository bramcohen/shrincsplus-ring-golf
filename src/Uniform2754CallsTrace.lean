import Std
namespace Uniform2754.Calls
inductive Width where
 | w16 | w32 | w64
 deriving DecidableEq
def Width.owners : Width → Nat
 | .w16 => 16 | .w32 => 32 | .w64 => 64
structure Layer where
 depth : Nat
 sites : Nat
 entries : Nat
 steps : Nat
structure Slot where
 depth : Nat
 site : Nat
 entry : Nat
 step : Nat
def Allowed (ls : List Layer) (x : Slot) : Prop :=
 ∃ l ∈ ls, x.depth = l.depth ∧ x.site < l.sites ∧
   x.entry < l.entries ∧ x.step < l.steps
structure Trace (ls : List Layer) where
 calls : List Slot
 valid : ∀ x ∈ calls, Allowed ls x
 once : calls.Nodup
def cap (j : Nat) : Nat :=
 if j < 4 then 7 else if j < 8 then 6 else if j < 32 then 8
 else if j < 44 then 7 else if j = 44 then 11 else 35
def fixed (w : Width) : List Layer :=
 ((List.range 46).drop 2).map fun j =>
  ⟨j, min (w.owners * 2^(j+1)) 2049, 1, cap j + 1⟩
def limits : Width → List Nat
 | .w16 => [9667,2319,1183,616,25,5]
 | .w32 => [9667,2319,1183,162,274,17,5]
 | .w64 => [9667,2319,1183,162,77,211,15,5]
def search (w : Width) : List Layer :=
 (limits w).zipIdx.map fun (n,j) =>
  ⟨j, 2^(j+1), n, if j+2 ≥ (limits w).length then 8 else 1⟩
structure Visit (w : Width) where
 base : Trace (fixed w)
 below : Trace (search w)
 offers : List (Fin 722181)
 distinct : (offers.map Fin.val).Nodup
 replay : Option (Fin 722181)
 accepted : ∀ i, replay = some i → offers.getLast? = some i
def Visit.work {w} (v : Visit w) := v.below.calls.length + v.offers.length
end Uniform2754.Calls
