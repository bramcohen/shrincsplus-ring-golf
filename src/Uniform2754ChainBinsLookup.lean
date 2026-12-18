import Uniform2754ChainBinsSigned
import Alias29QuickDiff
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

theorem lookupEq (b : ℕ) (t : Quad) (ht : ∀ i, t i ≤ Paths.cap b + 1) :
    Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b) univ t =
    Paths.countAt (Paths.packed b) t := by
  rw [lookup_eq (Paths.cap b) (Paths.vec b) (fun z i => Paths.bounded b z _),Paths.exactCount b t ht]
  unfold Uniform2754.ChainMask.count admitted
  apply congrArg Finset.card
  apply filter_congr
  intro y _
  simp only [mem_univ,forall_true_left,Paths.vec]

theorem fastWeight (b x y z w : ℕ) :
    Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b) id (Paths.tuple4 x y z w) =
      Paths.quickDiff b id x y z w := by
  rw [Paths.quickEq,Uniform2754.ChainMask.weight,_root_.Alias29.Transform.diff,_root_.Alias29.Transform.diff]
  apply congrArg
  funext s
  split
  · rename_i h
    rw [lookupEq _ _ h]
  rfl

def quick (b : ℕ) (r : Run) (t : Quad) :=
  let e := r.atom 2
  let m := Paths.restrictTo b e t
  if Paths.visits b e t then Paths.cnt b (m 0) (m 1) (m 2) (m 3) else 0

theorem quickEq (b : ℕ) (r : Run) (t : Quad) (ht : ∀ i, t i ≤ Paths.cap b + 1) :
    Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b) (asMask r) t = quick b r t := by
  rw [Uniform2754.ChainMask.column,lookup_eq (Paths.cap b) (Paths.vec b) (fun z i => Paths.bounded b z _)]
  have v : (∀ i ∈ (asMask r).auto, t i = Paths.cap b + 1) ↔ Paths.visits b (r.atom 2) t := by
    simp only [asMask,mem_filter,mem_univ,true_and,Paths.visits]
    exact forall_congr' fun i => forall_congr' fun _ => ⟨fun h => h.ge,fun h => le_antisymm (ht i) h⟩
  unfold quick
  dsimp only
  rw [if_congr v rfl rfl,Paths.cnt_eq b (Paths.restrictTo b (r.atom 2) t)
    (by intro i;unfold Paths.restrictTo;split;exact ht i;exact le_rfl),Paths.countedSends b _ _ ht]
  split
  · unfold Uniform2754.ChainMask.count
    apply congrArg Finset.card
    apply filter_congr
    intro y _
    simp only [asMask,mem_filter,mem_univ,true_and,Paths.sends]
  rfl

def evaluateOne (b : ℕ) (c : Kind) (live : Bool) (t : Quad) (x : Paired.Choice) : ℕ :=
  if x.shape = .dark then 0 else if decide (output x = .center) = live then
    quick b x.run t * unitCost false false 0 c x else 0

def evaluateList (u b : ℕ) (c : Kind) (live : Bool) (t : Quad) :=
  ((choices u b c).map (evaluateOne b c live t)).sum

theorem evaluateEq (u b : ℕ) (c : Kind) (live : Bool) (t : Quad)
    (ht : ∀ i, t i ≤ Paths.cap b + 1) :
    component u b c live t = evaluateList u b c live t := by
  have e (L : List Paired.Choice) (f : Paired.Choice → ℕ) :
      (∑ j : Fin L.length, f (L.get j)) = (L.map f).sum := by
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
    change ((List.finRange L.length).map (f ∘ L.get)).sum = _
    rw [←List.map_map,List.map_get_finRange]
  let L := choices u b c
  let f := evaluateOne b c live t
  have off : (∑ j : {j : Fin L.length // ¬(L.get j).shape ≠ .dark}, f (L.get j.val)) = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_pos (not_not.mp j.property)
  rw [evaluateList,←e,←Fintype.sum_subtype_add_sum_subtype
    (fun j => (L.get j).shape ≠ .dark),off,add_zero]
  apply sum_congr rfl
  intro j _
  dsimp only [choiceAt,evaluateOne]
  rw [if_neg j.property,quickEq _ _ _ ht]

#print axioms evaluateEq
#print axioms fastWeight
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
